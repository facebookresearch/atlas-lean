# Real values on two vertical lines force period two

Let $f:\mathbb C\to\mathbb C$ be entire. Suppose $f(iy)$ and $f(1+iy)$ are real for every $y\in\mathbb R$. Then $2$ is a period of $f$:

$$f(z+2)=f(z)\qquad(z\in\mathbb C).$$

The assertion does not say that $2$ is the least positive period.

## Depends on

- [Entire functions](../../entire-functions/growth-of-entire-functions-along-continua/entire.md): $f$ is complex differentiable at every point of $\mathbb C$.
- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): an entire function has a complex derivative at every point of the plane.
- [Imaginary axis](imag-axis.md): the two lines are the imaginary axis and its translate by one.
- [Real axis](real-axis.md): the values on both lines lie on the real axis, so conjugation fixes those values.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $a=0$ and $a=1$, put $h_a(\zeta)=f(a+i\zeta)$. Composition with this affine map preserves holomorphy, and $h_a$ is real on the real axis.
- [Schwarz reflection principle](../schwarz-reflection.md): applied on the closed upper half-plane, reflection gives an entire function agreeing with $h_a$ there and taking conjugate values at conjugate points.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the reflected function and $h_a$ agree on the open upper half-plane, so they agree everywhere. In the original coordinates the symmetry is $f(2a-\bar z)=\overline{f(z)}$. The two reflections $R_a(z)=2a-\bar z$ satisfy $R_1(R_0(z))=z+2$. Applying the symmetry twice cancels the two conjugations on the values and gives the period.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=223), v1.10 (November 5, 2026), §10.1. The period is posed as an exercise in Exercise 10.1.5, p. 223. The reflection used for each rotated coordinate is Theorem 10.1.1 and its proof, pp. 220–221.
