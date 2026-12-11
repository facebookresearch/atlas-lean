# Bichara's Lemma 2.1

For finitely many nonempty host and vector species and
at least one infectious host stage, the square of the next-generation basic reproduction
number equals the spectral radius of `vectorCycleMatrix p`.

The limiting totals are `Λ_h / μ` and `Λ_v / (μ_v + δ_v)`. The stage-`l` weight is
`ν / (μ + ν) * (∏ k < l, γ_k / α_k) / α_l`, equivalently the source's ratio of the
products `ν * ∏ k < l, γ_k` and `(μ + ν) * ∏ k ≤ l, α_k`. Here `α_k = μ + η_k + γ_k`,
and progression out of the terminal stage vanishes. `IsAdmissible` makes explicit the
nonnegative biological rates and strictly positive population and exit denominators implicit
in the limiting model; no irreducibility is required. The right-hand matrix is complexified
and its spectral radius converted to `ℝ`, matching the existing definition of `R0`.

## Sources

- Derdei Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*, arXiv:1807.02918 (2018), Section 1 (model), Section 2, Lemma 2.1, https://doi.org/10.48550/arXiv.1807.02918; published in Journal of Mathematical Analysis and Applications 475 (2019), 1532–1553, https://doi.org/10.1016/j.jmaa.2019.03.030.
