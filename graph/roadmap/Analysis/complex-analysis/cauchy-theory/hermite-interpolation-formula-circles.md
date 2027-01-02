# Hermite's interpolation formula on circles

Let `S` and `T` be natural numbers, `ε` a
real number with `-1/2 < ε < 1/2`, `P = ∏_{j = 1 - S}^{S - 1} (X - j)` and `Q = P^T`.
Let `Γ` be the circle `|ζ| = S` and, for `|j| < S`, `Γ_j` the circle `|ζ - j| = 1/2 - ε`, all
positively oriented. For every function `f` holomorphic on a neighbourhood of the closed disc
`|ζ| ≤ S` and every `z ∈ ℂ` with `|z| < S` and `|z - j| > 1/2 - ε` for `1 - S ≤ j ≤ S - 1`,

$$\frac{f(z)}{Q(z)} = \frac{1}{2 i \pi} \int_\Gamma \frac{f(\zeta)}{Q(\zeta)}
\frac{d\zeta}{\zeta - z}
- \frac{1}{2 i \pi} \sum_{j = 1 - S}^{S - 1} \sum_{\ell = 0}^{T - 1} \frac{f^{(\ell)}(j)}{\ell!}
\int_{\Gamma_j} \frac{(\zeta - j)^\ell}{Q(\zeta)} \frac{d\zeta}{\zeta - z}.$$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), read in arXiv:1105.1230v1, the proof of Proposition 5.1, p. 15, where the formula is credited to Cijsouw and Waldschmidt and `S ≥ 2`; the formula holds for every `S`. The case `T ≥ 1`, `0 < ε < 1/2`, `f` entire is a special case. The proof here is derived: Cauchy's formula at `z`, the deformation of `Γ` into the `Γ_j`, and the Taylor expansion of `f` at each `j`.
