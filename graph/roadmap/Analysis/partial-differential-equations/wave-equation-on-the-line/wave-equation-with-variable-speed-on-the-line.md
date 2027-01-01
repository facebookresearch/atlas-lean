# Wave equation with variable speed on the line

Let $c : \mathbb{R} \to (0, \infty)$ be infinitely differentiable, and let $\tilde C = c(x)\, \partial_x$ be the first-order operator $\tilde C v = c\, v_x$. For $x \in \mathbb{R}$ let $s \mapsto \varphi_s(x)$ be the maximal solution of the ordinary differential equation $y'(s) = c(y(s))$ with $y(0) = x$, defined on its maximal open interval $J_x \ni 0$, and let

$$
D = \{ (t, x) \in \mathbb{R}^2 : t \in J_x \text{ and } -t \in J_x \}.
$$

Let $f, g : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable. Then the function

$$
u(t, x) = \frac{1}{2} \bigl[ f(\varphi_{-t}(x)) + f(\varphi_t(x)) \bigr] + \frac{1}{2} \int_{-t}^{t} g(\varphi_s(x))\, ds, \qquad (t, x) \in D,
$$

where for $t < 0$ the integral is oriented, is the unique twice continuously differentiable function on $D$ satisfying

$$
u_{tt} = \tilde C^2 u = c\, \partial_x (c\, u_x) = c^2 u_{xx} + c\, c' u_x \quad \text{on } D, \qquad u(0, x) = f(x), \quad u_t(0, x) = g(x) \quad (x \in \mathbb{R}).
$$

## Depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): the maximal solutions $\varphi_\cdot(x)$ and their intervals $J_x$.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Maximal MFlow Domain](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-domain.md)

## Proof depends on

- [Composition of flow maps](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

- Prove that for $f\in C^1(\mathbb R)$, $\frac{d}{dt}f(\varphi_t(x))=c(\varphi_t(x))\,f'(\varphi_t(x))$ wherever $\varphi_t(x)$ is defined (Driver, 2003, §37.1, proof of Lemma 37.1, p. 787).
- Prove that for $f\in C^1(\mathbb R)$, $\frac{d}{dt}f(\varphi_t(x))=\bigl(\tilde C(f\circ\varphi_t)\bigr)(x)$ wherever $\varphi_t(x)$ is defined (Driver, 2003, §37.1, Lemma 37.1, (37.3), p. 787).
- Prove that $u(t,x)=f(\varphi_t(x))$ is the unique continuously differentiable solution of $u_t=\tilde Cu$ with $u(0,\cdot)=f$ on the domain of the flow (Driver, 2003, §37.1, Theorem 37.2, p. 788).
- Prove that for $h\in C^1(\mathbb R\times\mathbb R)$ every continuously differentiable solution of $u_t=\tilde Cu+h$ with $u(0,\cdot)=f$ equals $f(\varphi_t(x))+\int_0^th(\tau,\varphi_{t-\tau}(x))\,d\tau$ on the domain of the flow (Driver, 2003, §37.1, proof of Theorem 37.7(1), p. 790).
- Prove that $u(t,x)=f(\varphi_t(x))+\int_0^th(\tau,\varphi_{t-\tau}(x))\,d\tau$ is continuously differentiable and solves $u_t=\tilde Cu+h$ with $u(0,\cdot)=f$ (stated without proof in Driver, 2003, §37.1, Theorem 37.7(1), p. 790).

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (file dated June 9, 2003), Theorem 37.11 and Eqs. (37.17)–(37.18), §37.1.1, pp. 794–796, in the [author's copy of Parts XI and after](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf); the flow $e^{tC}(x) = \varphi_t(x)$ and its domain $\mathcal{D}(C)$ are Notation 6.15, p. 117, Theorem 6.21, p. 120, and §6.6, p. 121, in the [author's copy of Parts I–X](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf).
