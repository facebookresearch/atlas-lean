# Infectious Rhs

The infectious-edge component of Volz's vector field,
`r p_S p_I θ g₂(θ) / g₁(θ) - r p_I (1 - p_I) - μ p_I`, where `g_j` is `factorialPgf ν j`, `r` is the
transmission rate, `μ` the recovery rate, `θ` the probability of no transmission along an edge, and
`p_S`, `p_I` the conditional neighbor probabilities at a susceptible endpoint; division by zero is
read as `0`, and the expression is defined for every real argument. Volz (2008), as Miller (2011,
Section 3.1) restates it, has `dp_I/dt = r p_S p_I θ g″(θ) / g′(θ) - r p_I (1 - p_I) - μ p_I` for
probabilities `θ ∈ (0, 1]`.
