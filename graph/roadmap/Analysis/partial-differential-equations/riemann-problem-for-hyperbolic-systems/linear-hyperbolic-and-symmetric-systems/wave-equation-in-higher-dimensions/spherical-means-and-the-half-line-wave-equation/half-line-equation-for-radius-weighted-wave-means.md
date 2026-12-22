# Half-line equation for radius-weighted wave means

Let $u$ be a real $C^2$ solution of $u_{tt}=\sum_{j=1}^3\partial_{x_j}^2u$ on $\mathbb R^3\times(0,\infty)$. Assume $u$ and $u_t$ extend continuously to $\mathbb R^3\times[0,\infty)$, with initial values $u(\cdot,0)=g$ and $u_t(\cdot,0)=h$; the initial time derivative is from the right.

Fix any $x\in\mathbb R^3$. For $r>0$, write $S_r(x)=\partial B(x,r)$ and use the surface-area mean

$$
M_r f(x)=\frac{1}{4\pi r^2}\int_{S_r(x)}f(y)\,dS(y).
$$

Set $W(r,t)=rM_r(u(\cdot,t))(x)$. As a function of radius and time, $W$ satisfies

$$
\begin{aligned}
W_{tt}(r,t)&=W_{rr}(r,t) &&(r>0,\ t>0),\\
W(r,0)&=rM_r g(x),\qquad W_t(r,0)=rM_r h(x) &&(r>0).
\end{aligned}
$$

At the endpoint it extends by $W(0,t)=0$ for $t>0$. The unweighted value at the centre is recovered by $u(x,t)=\lim_{r\downarrow0}W(r,t)/r$ for $t>0$.

## Depends on

- [Spherical mean](../spherical-mean.md)
- [Euclidean three-space](../../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Surface measure on the boundary](../../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Limit of averages over shrinking spheres](limit-of-averages-over-shrinking-spheres.md)
- [Product rule for partial derivatives](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): gives the derivatives at positive times. For the initial right derivative the mean value theorem and uniform continuity of $u_t$ on the compact sphere over a bounded time interval yield the trace.

## Expansion

Attach the forward-time version of [Euler–Poisson–Darboux equation for spherical means of waves](../euler-poisson-darboux-equation.md) with continuous right-hand traces of the solution and its time derivative (Kinnunen, Lemma 6.13, (6.14), pp. 175–177).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.2, (6.2), p. 167](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=170) (forward Cauchy problem); [§6.3, (6.12) and Lemma 6.13, (6.14), pp. 175–177](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=178) (unweighted means).
- Kinnunen, [§6.4, pp. 177–179](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=180): the radius weighting on p. 177, the quadrant equation, initial and endpoint data and recovery limit on p. 178, and the sphere area on p. 179.
