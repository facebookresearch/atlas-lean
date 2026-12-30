# Vector field of the immunotherapy limit system

The right-hand side of the piecewise
quadratic system of the large-population limit at rescaled abundances `n`, with
`a(p) = netBirth M n p`, `⌊a⌋₊ = max a 0` and `⌊a⌋₋ = max (-a) 0`.

* At a cancer type `(g, p)`:
  `n_{(g,p)} ((1 - μ_g) ⌊a(p)⌋₊ - ⌊a(p)⌋₋ - d(p) - ∑_{(g̃,p̃)} c(p, p̃) n_{(g̃,p̃)} -`
  `∑_z t(z, p) n_z - ∑_{p̃} (s^g(p, p̃) + ∑_w s^g_w(p, p̃) n_w)) +`
  `∑_{p̃} n_{(g,p̃)} (s^g(p̃, p) + ∑_w s^g_w(p̃, p) n_w) +`
  `∑_{(g̃,p̃)} n_{(g̃,p̃)} μ_{g̃} m((g̃, p̃), (g, p)) ⌊a(p̃)⌋₊`.
* At a T-cell type `z`: `n_z (b(z) - d(z) + ∑_{(g,p)} b(z, p) n_{(g,p)})`.
* At a cytokine type `w`:
  `-n_w d(w) + ∑_{(g,p)} n_{(g,p)} ∑_z (ℓ^kill_w(z, p) t(z, p) + ℓ^prod_w(z, p) b(z, p)) n_z`.

## Sources

- Baar et al. (2016), Section 2.3, the system of Proposition 1, the source's Equations (2.4) (numbering of the preprint arXiv:1505.00452v3).
