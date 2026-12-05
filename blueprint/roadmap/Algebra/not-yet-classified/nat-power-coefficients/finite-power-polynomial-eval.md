# Finite Power Polynomial eval

For `N : ℕ`, `a : Fin N → ℚ`, and `x : ℚ`, `(ofFn N a).eval x = ∑ i : Fin N,
a i * x^i.val`.
