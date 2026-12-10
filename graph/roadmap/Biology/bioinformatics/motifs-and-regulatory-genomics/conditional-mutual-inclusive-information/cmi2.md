# CMI2 model: conditional mutual inclusive information

Let `p` be a positive joint density
of `(X, Y, Z)` on `ℝ × ℝ × ℝ^d` (`JointDensity`), with marginal densities
`p(x, z) = ∫ p(x, y, z) dy`, `p(y, z) = ∫ p(x, y, z) dx`, `p(x) = ∫ p(x, y, z) d(y, z)` and
`p(y) = ∫ p(x, y, z) d(x, z)`, and conditional densities `p(y | x, z) = p(x, y, z) / p(x, z)` and
`p(x | y, z) = p(x, y, z) / p(y, z)`; integrals are Bochner integrals against Lebesgue measure,
which vanish on non-integrable integrands, and `a / 0 = 0`. The edge-deletion densities are

`p_{X → Y}(x, y, z) = p(x, z) ∫ p(y | x', z) p(x') dx'`,
  `p_{Y → X}(x, y, z) = p(y, z) ∫ p(x | y', z) p(y') dy'`,

and the conditional mutual inclusive information is

`CMI2(X; Y | Z) = (D_KL(p ‖ p_{X → Y}) + D_KL(p ‖ p_{Y → X})) / 2 ∈ [0, ∞]`,

where `D_KL` is Mathlib's Kullback–Leibler divergence `InformationTheory.klDiv`, in nats, of the
measures with these densities with respect to Lebesgue measure. Its order is the dimension `d`.

## Sources

- X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen, "Conditional mutual inclusive information enables accurate quantification of associations in gene regulatory networks", Nucleic Acids Research 43 (2015), e31, Materials and Methods, Eqs. (5)–(7).
