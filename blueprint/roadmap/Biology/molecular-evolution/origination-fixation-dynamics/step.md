# Neutral recursion of copy-number frequencies under unequal recombination

For a real `r`,
`p : ℕ → ℝ` and a natural number `y`,

`step r p y = (1 - r) p y + r ∑ (y₁, y₂), p y₁ p y₂ T(y; y₁, y₂)`,

with `T(y; y₁, y₂) = trapezoid y₁ y₂ y` and the sum over all pairs of natural numbers, read as `0`
when it does not converge.

## Sources

- M. Otto, Y. Zheng, T. Wiehe, Genetics 221(3) (2022) iyac052 (the version read): Results, "y-only model", equation (4) under neutrality; Appendix, proof of Proposition 1.
