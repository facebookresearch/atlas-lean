# Time centring on the path graph

For the path-graph model with division rates `a`,
death rates `b` and edge rates `u`, write `λ_j = a_j - b_j` and `λ = λ_0`. If `λ > 0`, `u_j > 0`
for every `j ≤ n`, and `λ_j < λ` for every `1 ≤ j ≤ n`, then

$$\mu = \frac{1}{\lambda} \log \frac{\lambda^2}{a_0 u_0} +
  \frac{1}{\lambda} \sum_{j < n} \log \frac{\lambda - \lambda_{j+1}}{u_{j+1}}.$$

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, equation (9) (right-hand side).
