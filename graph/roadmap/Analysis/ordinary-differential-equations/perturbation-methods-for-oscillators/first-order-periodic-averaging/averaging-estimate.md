# Error over the averaging time scale

Let $n\ge1$, $x_0\in\mathbb R^n$ and $f:\mathbb R^n\times\mathbb R\to\mathbb R^n$ be $C^1$, with $f(x,t+2\pi)=f(x,t)$. Assume there is a finite $L\ge0$ such that $\|f(x,t)-f(z,t)\|\le L\|x-z\|$ for all states $x,z$ and times $t$, using the Euclidean norm. Set

$$
\bar f(x)=\frac{1}{2\pi}\int_0^{2\pi} f(x,t)\,dt,\qquad
M_r=\sup_{\|x-x_0\|<r,\ t\in\mathbb R}\|f(x,t)\|.
$$

Fix $r>0$ with $0<M_r<\infty$. For $\varepsilon>0$ let $x_\varepsilon,z_\varepsilon$ denote the solutions with common initial point $x_0$:

$$
x_\varepsilon'=\varepsilon f(x_\varepsilon,t),\qquad
z_\varepsilon'=\varepsilon\bar f(z_\varepsilon),\qquad
x_\varepsilon(0)=z_\varepsilon(0)=x_0.
$$

There are $C,\varepsilon_0>0$ such that for every $0<\varepsilon\le\varepsilon_0$ the solutions exist throughout the indicated interval and satisfy

$$
\|x_\varepsilon(t)-z_\varepsilon(t)\|\le C\varepsilon
\qquad\text{for all } |t|\le\frac{r}{\varepsilon M_r}.
$$

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open metric ball](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Classical solution of an initial value problem](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Mean over one period in each coordinate](../../dependence-on-initial-data/period-mean.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz fields](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Integral of a derivative](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an integral at its upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Differentiation under the integral sign](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Boundedness of a continuous map on a compact space](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Norm bound for an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Grönwall’s integral inequality](../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=11), University of California, Davis, Spring 2004, Chapter 5, §5.3, Theorems 5.5–5.6, pp. 82–83 (the error estimate with $r$ denoting the smaller radius $\widetilde R$).
