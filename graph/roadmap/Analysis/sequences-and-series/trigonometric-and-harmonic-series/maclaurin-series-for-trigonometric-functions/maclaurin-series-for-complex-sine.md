# Maclaurin series for complex sine

For every $z\in\mathbb C$, the following series converges absolutely and has sum equal to the complex sine at $z$:

$$
\sum_{n=0}^\infty (-1)^n\frac{z^{2n+1}}{(2n+1)!} = \sin z.
$$

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Taylor Series,” subsection “Maclaurin series”](https://complex-analysis.com/content/taylor_series.html#section4), third line of the six-series display before the exercise.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.hasSum_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L77 "Complex.hasSum_sin").
