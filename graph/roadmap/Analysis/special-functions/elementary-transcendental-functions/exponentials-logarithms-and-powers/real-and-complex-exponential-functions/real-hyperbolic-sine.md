# Real hyperbolic sine

For a real number $x$, regard $x$ as a complex number with zero imaginary part.
Define $\sinh x$ to be the real part of its [complex hyperbolic sine](complex-hyperbolic-sine.md):

$$
\sinh x=\operatorname{Re}\!\left(\frac{\exp(x)-\exp(-x)}{2}\right),
$$

where $\exp$ on the right is the complex exponential.

## Sources

- Mathlib, [`Real.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L91-L94) and [`Complex.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L46-L49).
