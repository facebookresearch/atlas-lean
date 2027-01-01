# Maclaurin series of the complex sine

For every $z\in\mathbb C$, the series

$$
\sum_{n=0}^{\infty}\frac{(-1)^n z^{2n+1}}{(2n+1)!}
$$

converges to $\sin z$ (as a sum over the nonnegative integers, with convergence of finite subsums directed by inclusion).

## Sources

Source: Mathlib, [`Complex.hasSum_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L77 "Complex.hasSum_sin").
