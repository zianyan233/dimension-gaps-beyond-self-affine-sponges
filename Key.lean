import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite chord estimates. All weights and errors are real.
   Time k means k letters have already been removed. -/
namespace Chord

theorem ratio (a c R S : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (init : R 0 = S 0) (pos : ∀ k, 0 ≤ R k) (cp : ∀ k, 0 ≤ c k)
    (r : ∀ k, R (k+1) = R k * a k)
    (s : ∀ k, S (k+1) = S k * c k)
    (dom : ∀ k, a k ≤ q * c k) (n : ℕ) : R n ≤ q^n * S n := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [r,s,pow_succ]
    calc
      _ ≤ R n * (q*c n) := mul_le_mul_of_nonneg_left (dom n) (pos n)
      _ ≤ (q^n*S n) * (q*c n) := mul_le_mul_of_nonneg_right ih (mul_nonneg hq (cp n))
      _ = _ := by ring

-- A single earlier direction, with the step at time k+1 included.
theorem feed {r s c q m u e : ℝ}
    (he : 0 ≤ e) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (h : r ≤ q*s) (hc : 1 ≤ m*c) (hs : 0 ≤ s) :
    r*(e*u) ≤ e*m*q*(s*c*u) := by
  have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg he hu)
  have h2 := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (mul_nonneg hq hs) (mul_nonneg he hu))
  linarith only [h1,h2]

theorem edge {x y r a E : ℝ} (hr : 0 ≤ r)
    (lo : a*y - E ≤ x) (hi : x ≤ a*y + E) :
    r*a*y - r*E ≤ r*x ∧ r*x ≤ r*a*y + r*E := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo hr]
  · linarith only [mul_le_mul_of_nonneg_left hi hr]

-- The potential at time k is b*q^k*M.
theorem drift (w : ℕ → ℝ) (q b M : ℝ) (n : ℕ)
    (step : ∀ k, k < n →
      w (k+1) - b*(1-q)*q^k*M ≤ w k ∧ w k ≤ w (k+1) + b*(1-q)*q^k*M)
    (k : ℕ) (hk : k ≤ n) :
    w n - b*(q^k-q^n)*M ≤ w k ∧ w k ≤ w n + b*(q^k-q^n)*M := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k; simp
  | succ n ih =>
    by_cases he : k = n+1
    · subst k; simp
    obtain ⟨l,u⟩ := ih (fun i hi => step i (by omega)) (by omega)
    obtain ⟨a,c⟩ := step n (by omega)
    rw [pow_succ]
    constructor <;> linarith only [l,u,a,c]

structure Data (I : Type) where
  n : I → ℕ
  w : I → ℕ → ℝ
  scale : I → ℝ
  q : ℝ
  b : ℝ
  g : ℝ
  M : ℝ
  D : ℝ
  dist : ℝ
  hq : 0 ≤ q
  small : q ≤ 1
  hb : 0 ≤ b
  hg : 0 < g
  sep : g ≤ 1
  tiny : 4*b ≤ g
  hm : 0 ≤ M
  hd : 0 ≤ D
  peak : ∃ i k, k ≤ n i ∧ M = w i k
  largest : ∃ i, scale i = D ∧ g*scale i ≤ w i (n i)
  upper : ∀ i, scale i ≤ D
  start : ∀ i, w i 0 ≤ dist
  initial : dist ≤ M
  terminal : ∀ i, w i (n i) ≤ scale i
  increment : ∀ i k, k < n i →
      w i (k+1) - b*(1-q)*q^k*M ≤ w i k ∧
      w i k ≤ w i (k+1) + b*(1-q)*q^k*M

variable {I : Type} (A : Data I)

theorem uniform (i : I) (k : ℕ) (h : k ≤ A.n i) :
    A.w i (A.n i) - A.b*A.M ≤ A.w i k ∧ A.w i k ≤ A.scale i + A.b*A.M := by
  obtain ⟨l,u⟩ := drift _ _ _ _ _ (A.increment i) k h
  have z := A.terminal i
  have p : A.q^k ≤ 1 := by
    clear l u h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih A.hq).trans (by simpa using A.small)
  have nn : 0 ≤ A.q^(A.n i) := pow_nonneg A.hq _
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show A.q^k - A.q^(A.n i) ≤ 1 by linarith only [p,nn]) A.hb) A.hm
  constructor <;> linarith only [l,u,z,e]

theorem compare : A.g*A.D ≤ 2*A.dist ∧ A.dist ≤ 2*A.D := by
  obtain ⟨i,k,hk,h⟩ := A.peak
  have hu := (uniform A i k hk).2
  have hM : A.M ≤ 2*A.D := by
    linarith only [h,hu,A.upper i,A.hm,
      mul_le_mul_of_nonneg_right (show 4*A.b ≤ 1 from A.tiny.trans A.sep) A.hm]
  obtain ⟨j,hj,sep⟩ := A.largest
  have hl := (uniform A j 0 (Nat.zero_le _)).1
  rw [hj] at sep
  exact ⟨by linarith only [hl,sep,A.start j,mul_le_mul_of_nonneg_left hM A.hb,
    mul_le_mul_of_nonneg_right A.tiny A.hd], A.initial.trans hM⟩

-- Transfer a strict gap from two opposite dimension inequalities.
theorem transport {α W U W' U' : ℝ} (ha : 0 < α)
    (margin : U < α^2*W) (witness : α*W ≤ W') (back : α*U' ≤ U) :
    U' < W' := by
  by_contra h
  have v := mul_le_mul_of_nonneg_left (le_of_not_gt h) ha.le
  have t := mul_le_mul_of_nonneg_left witness ha.le
  linarith only [v,t,margin,back]

-- Dimension counting: N scalar observations beat p real parameters.
theorem thin {p s N : ℝ} (h : p < (1-s)*N) : p + s*N < N := by
  linarith

#print axioms ratio
#print axioms feed
#print axioms edge
#print axioms drift
#print axioms uniform
#print axioms compare
#print axioms transport
#print axioms thin
end Chord

namespace Coding
open MeasureTheory Set
open scoped NNReal ENNReal

variable {Ω X Y : Type} [MeasurableSpace Ω] [MetricSpace X] [MetricSpace Y]

noncomputable def fullDim (x : Ω → X) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ S : {s : Set Ω // μ sᶜ = 0}, dimH (x '' S.val)

abbrev Stationary (σ : Ω → Ω) :=
  {μ : Measure Ω // IsProbabilityMeasure μ ∧ Measure.map σ μ = μ}

noncomputable def dyn (σ : Ω → Ω) (x : Ω → X) : ℝ≥0∞ :=
  ⨆ ν : Stationary σ, fullDim x ν.val

variable {x : Ω → X} {y : Ω → Y} {r C L : ℝ≥0}

theorem image (μ : Measure Ω) {f : X → Y} (h : HolderWith C r f) (hr : 0 < r)
    (p : ∀ a, f (x a) = y a) : fullDim y μ ≤ fullDim x μ / ↑r := by
  let _inst : Nonempty {s : Set Ω // μ sᶜ = 0} := ⟨⟨univ, by simp⟩⟩
  have nz : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  unfold fullDim
  rw [ENNReal.iInf_div (fun h0 => (nz h0).elim)]
  apply iInf_mono
  intro S
  have eq : y = f ∘ x := funext fun a => (p a).symm
  rw [eq,Set.image_comp]
  exact h.dimH_image_le hr _

theorem gap (σ : Ω → Ω) (μ : Measure Ω)
    {f : X → Y} {g : Y → X} (hf : HolderWith C r f) (hg : HolderWith L r g)
    (hr : 0 < r) (p : ∀ a, f (x a) = y a) (t : ∀ a, g (y a) = x a)
    (margin : dyn σ x / ↑r / ↑r < fullDim x μ) :
    dyn σ y < fullDim y μ ∧ fullDim y μ ≤ dimH (range y) := by
  have upper : dyn σ y ≤ dyn σ x / ↑r := by
    apply iSup_le
    intro ν
    exact (image ν.val hf hr p).trans
      (ENNReal.div_le_div_right (le_iSup (fun ζ : Stationary σ => fullDim x ζ.val) ν) _)
  constructor
  · by_contra! bad
    exact (not_le.mpr margin) ((image μ hg hr t).trans
      (ENNReal.div_le_div_right (bad.trans upper) _))
  · let S : {s : Set Ω // μ sᶜ = 0} := ⟨univ, by simp⟩
    exact (iInf_le (fun A : {s : Set Ω // μ sᶜ = 0} => dimH (y '' A.val)) S).trans
      (dimH_mono (image_subset_range _ _))

#print axioms image
#print axioms gap
end Coding

namespace Chord
-- Use the earliest row attaining D. No terminal separation is required
-- from a later row with the same break.
theorem firstBreak (n : ℕ → ℕ) (s : ℕ → ℝ)
    (i : ℕ)
    (earliest : ∀ j, j < i → s j < s i)
    (order : ∀ j, j < i → n i ≤ n j)
    (common : ∀ j, j < i → n i = n j → s i ≤ s j) :
    ∀ j, j < i → n i < n j := by
  intro j hji
  exact lt_of_le_of_ne (order j hji) (fun he => (earliest j hji).not_ge (common j hji he))
#print axioms firstBreak
end Chord

namespace Coding
open MeasureTheory Set
open scoped NNReal ENNReal

-- The observation spaces may have different dimensions at each test.
theorem residualGap
    {Ω X P J : Type} [MeasurableSpace Ω] [MetricSpace X]
    [TopologicalSpace P] [BaireSpace P] [Countable J]
    {Y : P → Type} [∀ p, MetricSpace (Y p)]
    {Z : J → Type} [∀ j, TopologicalSpace (Z j)]
    (σ : Ω → Ω) (μ : Measure Ω) (x : Ω → X) (y : ∀ p, Ω → Y p)
    (obs : ∀ j, P → Z j) (good : ∀ j, Set (Z j))
    (oc : ∀ j, Continuous (obs j)) (oo : ∀ j, IsOpenMap (obs j))
    (go : ∀ j, IsOpen (good j)) (gd : ∀ j, Dense (good j))
    {r : ℝ≥0} (hr : 0 < r) (margin : dyn σ x / ↑r / ↑r < fullDim x μ)
    (maps : ∀ p, ∃ (f : X → Y p) (g : Y p → X) (C L : ℝ≥0),
      HolderWith C r f ∧ HolderWith L r g ∧ (∀ a, f (x a) = y p a) ∧
      (∀ a, g (y p a) = x a)) :
    Dense {p | (∀ j, obs j p ∈ good j) ∧
      dyn σ (y p) < fullDim (y p) μ ∧ fullDim (y p) μ ≤ dimH (range (y p))} := by
  have hd : Dense (⋂ j, (obs j) ⁻¹' good j) :=
    dense_iInter_of_isOpen (fun j => (go j).preimage (oc j))
      (fun j => (gd j).preimage (oo j))
  apply hd.mono
  intro p hp
  obtain ⟨f,g,C,L,hf,hg,u,v⟩ := maps p
  exact ⟨fun j => mem_iInter.mp hp j, gap σ μ hf hg hr u v margin⟩

#print axioms residualGap
end Coding
