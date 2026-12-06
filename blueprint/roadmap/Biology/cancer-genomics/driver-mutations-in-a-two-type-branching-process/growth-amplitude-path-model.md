# Growth amplitudes on the path graph

For the path-graph model with division rates `a`,
death rates `b` and edge rates `u`, and every vertex `k` of `0 → 1 → ⋯ → n + 1`,

$$\Phi_k = \prod_{j < k} \frac{u_j}{\lambda - \lambda_{j+1}},$$

where `λ_j = a_j - b_j` and `λ = λ_0` (at the target this is the same formula, `φ/(λ - λ(x))`).

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Materials and methods (`Φ_x` for the path graph).
