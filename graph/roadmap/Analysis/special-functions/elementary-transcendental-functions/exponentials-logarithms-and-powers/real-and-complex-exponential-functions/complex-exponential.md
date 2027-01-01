# Complex exponential

For $z\in\mathbb C$, the **complex exponential** $e^z=\exp(z)$ is the limit of the Cauchy sequence of partial sums

$$
s_n=\sum_{m=0}^{n-1}\frac{z^m}{m!},\qquad n=0,1,2,\ldots .
$$

The empty sum $s_0$ is $0$. The constant term is $1$, including when $z=0$.

## Sources

- Mathlib, [`Complex.exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62-L63 "Complex.exp") and the [defining sequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L57-L58 "Complex.exp'").
