# Accumulated divergence along a homoclinic orbit

**Definition (notation for Teschl, §13.3, p. 337, (13.22)).** Let $U\subseteq\mathbb{R}^2$ be open and let $f:U\to\mathbb{R}^2$ be a $C^1$ vector field. Write $\Phi(r,x)$ for its maximal flow, so $\Phi(0,x)=x$ for $x\in U$ and $\partial_r\Phi(r,x)=f(\Phi(r,x))$ wherever the flow is defined. Let $p_0\in U$ be an equilibrium, meaning $f(p_0)=0$. Let $a\in U\setminus\{p_0\}$ lie on a nonconstant homoclinic orbit to $p_0$: the trajectory $r\mapsto\Phi(r,a)$ is defined for all $r\in\mathbb{R}$ and converges to $p_0$ as $r\to+\infty$ and as $r\to-\infty$.

For orbit time $s\in\mathbb{R}$, the accumulated divergence from $a$ is the oriented integral

$$D_a(s)=\int_0^s \operatorname{div} f(\Phi(r,a))\,dr,$$

where $\operatorname{div} f(x)$ is the trace of the derivative of $f$ at $x$.

## Depends on

- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), AMS GSM 140, §13.3, p. 337, equations (13.22)–(13.23). For the planar system, flow, and trace of the linearization, see p. 334, (13.10), and p. 336, (13.15)–(13.17).
