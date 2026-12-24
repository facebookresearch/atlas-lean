# Gradient of a scalar function

Let $E$ be a Hilbert space over $\mathbb K=\mathbb R$ or $\mathbb C$, with inner product linear in its second argument. Let $f:E\to\mathbb K$ and $x\in E$. The **gradient** $\nabla f(x)$ is the vector representing the Fréchet derivative over $\mathbb K$:

$$
\langle \nabla f(x),v\rangle=Df(x)[v]\qquad(v\in E).
$$

At a point where $f$ is not differentiable over $\mathbb K$, the derivative and the gradient are both taken to be zero.

## Sources

- Mathlib, [`gradient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Gradient/Basic.lean#L83 "gradient").
