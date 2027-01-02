# Uniform stability in displacement and velocity for the wave on the line

For $i=1,2$, let $u_i:\mathbb R^2\to\mathbb R$ solve the unit-speed equation $\partial_t^2 u_i=\partial_x^2 u_i$ classically on the whole line, with initial displacement $u_i(x,0)=g_i(x)$ and initial velocity $\partial_tu_i(x,0)=h_i(x)$. Take real $g_i\in C^2(\mathbb R)$ and $h_i\in C^1(\mathbb R)$. Suppose the two differences of data have finite supremum norms, where $\|a\|_\infty=\sup_{y\in\mathbb R}|a(y)|$.

At every $x\in\mathbb R$ and every $t\ge0$,

$$
 |u_1(x,t)-u_2(x,t)|\le \|g_1-g_2\|_\infty+t\,\|h_1-h_2\|_\infty.
$$

In particular, if each initial error is at most $\varepsilon$, then the displacement error at time $t$ is at most $(1+t)\varepsilon$ uniformly in space.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Extended supremum norm on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): represents each classical solution with its own data.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): in the difference of the two solution formulas, bound the velocity integral by the integral of the absolute difference. Its interval has length $2t$ and its coefficient is $1/2$; the two displacement values each have coefficient $1/2$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.2, Remark 6.5(4), p. 170](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=173); [Theorem 6.4, p. 169](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=172) (classical data and the unit-speed solution). For the integral estimate, pinned Mathlib gives [the interval bound by a uniform norm bound times the interval length](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L776-L778).
