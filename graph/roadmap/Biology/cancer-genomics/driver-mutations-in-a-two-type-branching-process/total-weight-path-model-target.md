# Total weight of the target on the path graph

For the path-graph model with division
rates `a`, death rates `b` and edge rates `u`, the total weight of the target `n + 1` is

$$\varphi_{n+1} = u_0 \prod_{j < n} \frac{u_{j+1}}{\lambda - \lambda_{j+1}},$$

where `λ_j = a_j - b_j` and `λ = λ_0`; in the source's numbering this is
`ϕ_N = ν(1, 2) ∏_{i=2}^{N-1} ν(i, i+1)/(λ - λ(i))`.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General framework (the path-graph example after equation (3)).
