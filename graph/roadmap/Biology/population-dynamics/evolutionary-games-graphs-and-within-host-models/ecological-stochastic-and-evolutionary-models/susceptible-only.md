# The susceptible-only equilibrium

Let `b₀ > a₀` and `S₁ = K (1 - a₀ / b₀)`. Then
`S₁ > 0` and `E₁ = (S₁, 0, 0)` is an equilibrium of the dual-fear SIP model. If moreover
`a₁ > e₀ K (1 - a₀ / b₀)` and `a₂ > d₂ (K - a₀ K / b₀)ʳ`, then `E₁` is locally exponentially
stable (in particular Lyapunov stable and attracting the solutions that start near it), and every
state near `E₁` is the initial state of a solution on `[0, ∞)`.

The source's version: `E₁` is feasible for `b₀ > a₀` and locally asymptotically stable under
`a₀ < b₀`, `a₁ > e₀ K (1 - a₀ / b₀)` and `a₂ > d₂ (K - a₀ K / b₀)ʳ`.

## Sources

- Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772v1, Section 4.1 (ii) and Theorem 4.1; the stability statement is obtained here from Lyapunov's indirect method for a vector field that is `C¹` near the equilibrium, whose Jacobian matrix at `E₁` is upper triangular with diagonal entries `a₀ - b₀`, `e₀ S₁ - a₁` and `d₂ S₁ʳ - a₂`.
