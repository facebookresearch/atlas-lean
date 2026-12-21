# Step Rate

The **rate `Λ_{k+1}(m₀)` of `(k + 1)`-step rescue** of a genotype with growth rate `m₀`:
`stepRate P 0 m₀ = U ∫_0^{m_max} f(m | m₀) p_est(m) dm` (one step, Eq. 5) and
`stepRate P (k + 1) m₀ = U ∫_{-∞}^{m_max} f(m | m₀) (1 - p_est(m)) p(m, Λ_{k+1}(m)) dm`
(Eqs. 6 and 7: a first-step mutant that does not establish and whose lineage produces
`(k + 1)`-step rescue lineages).

## Sources

- Osmond, Otto and Martin (2020), Eqs. 5–7.
