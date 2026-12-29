# Dimension gaps beyond self-affine sponges

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741494)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Das–Simmons, Questions 9.4, p. 131](https://d-nb.info/1132306523/34#page=47). In every dimension at least three there are real-analytic expanding repellers that are not finite self-affine attractors, with a log-periodic law of dimension strictly above the supremum over invariant probabilities. The gap survives sparse couplings and small triangular perturbations preserving symbolic projections. No general variational formula is claimed.

[Das–Simmons，Questions 9.4，第131页](https://d-nb.info/1132306523/34#page=47)。在每一维 d≥3 构造实解析膨胀排斥子，其集合不是任何有限自仿射吸引子。对数周期乘积律的维数严格超过所有不变概率测度的维数上确界。稀疏耦合和保持符号投影的小三角扰动均保留间隙；不声称一般变分公式。

## Verification

Lean 4.36.0 with Mathlib; sh verify.sh with compiled dependencies on LEAN_PATH. Twelve standard axiom reports. Chord.compare proves a finite comparison from increment and terminal data. Coding.gap and Coding.residualGap prove Hausdorff-dimension transfer and density given compatible Hölder maps, a reference margin and open observation tests. Constructing these inputs, sparse coupling and the exclusions of affine models are paper proofs. Seven-page offline TeX build.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Das and Simmons, Invent. Math. 210 (2017), 85–134, §9 Questions 9.4, p. 131](https://d-nb.info/1132306523/34#page=47)
- [Original article](https://doi.org/10.1007/s00222-017-0725-5)
- [Correction: scope of Theorems 2.7–2.11 and 2.15](https://doi.org/10.1007/s00222-025-01395-0)
- [Barral and Brunet, related inhomogeneous measures in fractal percolation](https://arxiv.org/abs/2505.11721v3)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
