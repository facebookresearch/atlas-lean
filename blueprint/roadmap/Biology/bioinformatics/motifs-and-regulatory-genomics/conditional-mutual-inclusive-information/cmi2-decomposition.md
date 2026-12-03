# CMI2 model: decomposition of conditional mutual inclusive information

Let `p` be a
positive joint density of `(X, Y, Z)` on `ℝ × ℝ × ℝ^d` (`JointDensity`), with marginal densities
`p(x, z) = ∫ p(x, y, z) dy`, `p(y, z) = ∫ p(x, y, z) dx`, `p(z) = ∫ p(x, y, z) d(x, y)`,
`p(x) = ∫ p(x, y, z) d(y, z)` and `p(y) = ∫ p(x, y, z) d(x, z)`, conditional densities
`p(y | x, z) = p(x, y, z) / p(x, z)`, `p(x | y, z) = p(x, y, z) / p(y, z)`,
`p(y | z) = p(y, z) / p(z)` and `p(x | z) = p(x, z) / p(z)`, and

`q(y | z) = ∫ p(y | x', z) p(x') dx'`,  `r(x | z) = ∫ p(x | y', z) p(y') dy'`;

integrals are Bochner integrals against Lebesgue measure, which vanish on non-integrable
integrands, and `a / 0 = 0`. Let `CMI(X; Y | Z)` be the conditional mutual information of the law
of `(Z, (X, Y))` (`InformationTheory.conditionalMutualInformation`), and let
`K_q = E_Z D_KL(p(· | Z) ‖ q(· | Z))` and `K_r = E_Z D_KL(p(· | Z) ‖ r(· | Z))` be the integrals,
against the law of `Z`, of Mathlib's Kullback–Leibler divergence between the measures with
densities `p(· | z)` and `q(· | z)` in `y`, and `p(· | z)` and `r(· | z)` in `x`. Then, as an
identity in `[0, ∞]`, in nats, with `CMI2(X; Y | Z)` as in `cmi2`,

`CMI2(X; Y | Z) = CMI(X; Y | Z) + K_q / 2 + K_r / 2`,

and:

* `CMI(X; Y | Z) ≤ CMI2(X; Y | Z)`;
* if `log (p(X, Y | Z) / (p(X | Z) p(Y | Z)))` is integrable under `p`, then `CMI(X; Y | Z)` is
  its expectation; otherwise `CMI(X; Y | Z) = ∞`; and that expectation is nonnegative;
* if `X` is independent of `Z` under `p`, then `q(y | z) = p(y | z)` for every `y` and
  Lebesgue-almost every `z`;
* if `Y` is independent of `Z`, then `r(x | z) = p(x | z)` for every `x` and almost every `z`;
* if `X` and `Y` are both independent of `Z`, then `CMI2(X; Y | Z) = CMI(X; Y | Z)`;
* if `Z` is absent (`d = 0`), then `CMI2(X; Y | Z) = D_KL(p_{XY} ‖ p_X ⊗ p_Y)`, the mutual
  information of `X` and `Y`, where `p_{XY}`, `p_X` and `p_Y` are the laws of `(X, Y)`, `X` and
  `Y`.

## Sources

- X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen, "Conditional mutual inclusive information enables accurate quantification of associations in gene regulatory networks", Nucleic Acids Research 43 (2015), e31, Materials and Methods, Eqs. (5)–(8), with the proof of Eq. (8) in the Supplementary Data, Eq. (S5).
