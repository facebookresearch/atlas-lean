# Path weight

For a path `p = (p₁, p₂, …, p_{l+1})`,
`w(p) = ν(p₁, p₂) ∏_{i=2}^{l} ν(p_i, p_{i+1}) / (λ - λ(p_i))`, the transition rates along the
path divided by the fitness costs `λ - λ(p_i)` of its interior vertices. Lists with fewer than
two vertices have weight `1`. Division by `0` gives `0`.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General framework, equation (2).
