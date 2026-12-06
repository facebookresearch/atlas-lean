# Conditional survival given the path (Cox description)

For every measurable set `B` of
paths and `t ≥ 0`, `Pr(T > t, Y ∈ B) = E[exp(-m_Y(t)); Y ∈ B]`: given the path,
`Pr(T ≤ t | Y) = 1 - exp(-∫_0^t r(Y, u) du)`.

## Sources

- D. R. Cox, "Some statistical methods connected with series of events", Journal of the Royal Statistical Society, Series B 17 (1955), 129–157, doi:10.1111/j.2517-6161.1955.tb00188.x; J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.2, Eq. (23).
