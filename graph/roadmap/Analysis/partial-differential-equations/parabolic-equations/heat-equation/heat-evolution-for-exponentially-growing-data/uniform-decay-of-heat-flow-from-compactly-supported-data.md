# Uniform decay of heat flow from smooth compactly supported data

Let $n\ge1$, let $g\in C_c^\infty(\mathbb R^n)$ be real, and let $u$ denote its whole-space heat evolution with diffusivity one:

$$
 u(x,t)=(4\pi t)^{-n/2}\int_{\mathbb R^n} e^{-|x-y|^2/(4t)}g(y)\,dy,\qquad t>0.
$$

For every $t>0$,

$$
 \sup_{x\in\mathbb R^n}|u(x,t)|\le (4\pi t)^{-n/2}\int_{\mathbb R^n}|g(y)|\,dy.
$$

Thus $u(\cdot,t)$ tends uniformly to zero as $t\to\infty$. The estimate uses the total absolute mass of the initial data and does not require a sign condition.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Heat convolution](../heat-convolution.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): first put an absolute value inside the heat representation integral.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): the exponential factor is at most one for $t>0$. The bound that remains is independent of $x$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.2, Remarks 5.3(4), p. 151](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=154), using [the Gaussian representation (5.2), p. 150](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=153) and [§3.10, Theorem 3.31, p. 92](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=95) for the stated initial-data class.
