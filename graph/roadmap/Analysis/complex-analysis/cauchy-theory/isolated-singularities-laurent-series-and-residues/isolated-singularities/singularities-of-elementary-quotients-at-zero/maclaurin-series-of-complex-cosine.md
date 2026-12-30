# Maclaurin series of complex cosine

For every $z\in\mathbb C$, the following series converges unconditionally to the [complex cosine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md) of $z$:

$$
\cos z=\sum_{n=0}^{\infty}\frac{(-1)^n z^{2n}}{(2n)!}.
$$

## Sources

- The mathlib Community, *mathlib4*, [`Complex.hasSum_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L71 "Complex.hasSum_cos"), at the pinned revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
