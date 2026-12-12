# Replicator dynamics with migration on a community network

For an interaction matrix
`W` between communities, rewards `r : ℝ^A → ℝ^A` and migration rates `μ h k` from community `h`
to community `k`, the vector field on states `x : A → H → ℝ` (`x i h` is the fraction of the
population that is in community `h` and plays action `i`) given by
`(Σ_k μ_{kh} x_{ik} - x_{ih} Σ_k μ_{hk}) + η_h Σ_k x_{ik} W_{hk} r_i(y) -
x_{ih} Σ_j Σ_k x_{jk} W_{hk} r_j(y)`, where `η_h = Σ_j x_{jh}` is the density of community `h`
and `y = (Σ_l x_{il})_i` is the population state.

## Sources

- A. Govaert, L. Zino and E. Tegling, IEEE Control Syst. Lett. 6 (2022) 2695–2700, numbering of arXiv:2203.00371v1 (the version read): Section II, equations (2), (3) and (6).
