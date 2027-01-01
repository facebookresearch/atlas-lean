# Reflected data formula for radius-weighted wave means

Let $u$ be a real $C^2$ solution of $u_{tt}=\sum_{j=1}^3\partial_{x_j}^2u$ on $\mathbb R^3\times(0,\infty)$. Assume $u$ and $u_t$ extend continuously to $\mathbb R^3\times[0,\infty)$, with initial values $u(\cdot,0)=g$ and $u_t(\cdot,0)=h$; the initial time derivative is from the right. Fix $x\in\mathbb R^3$. For $s>0$ let $M_s f(x)$ be the integral of $f$ over $\partial B(x,s)$ with respect to surface area, divided by $4\pi s^2$. Form the two profiles

$$
A(s)=sM_s g(x),\qquad B(s)=sM_s h(x),\qquad A(0)=B(0)=0,
$$

where the mean formulas are used only for $s>0$. Write $W(r,t)=rM_r(u(\cdot,t))(x)$ for $r>0$ and $W(0,t)=0$. For $r,t\ge 0$ its value is given by

$$
W(r,t)=
\begin{cases}
\displaystyle\frac{A(r+t)+A(r-t)}2+\frac12\int_{r-t}^{r+t}B(s)\,ds,& r\ge t,\\[6pt]
\displaystyle\frac{A(t+r)-A(t-r)}2+\frac12\int_{t-r}^{t+r}B(s)\,ds,&r<t.
\end{cases}
$$

## Depends on

- [Spherical mean](../spherical-mean.md)
- [Euclidean three-space](../../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Surface measure on the boundary](../../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Half-line equation for radius-weighted wave means](half-line-equation-for-radius-weighted-wave-means.md)

## Expansion

Attach the odd-reflection formula for the half-line wave with zero endpoint displacement (Kinnunen, §6.2, Remark 6.8 and (6.9), pp. 172–173).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.2, (6.2), p. 167](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=170) (unit-speed forward wave); [Remark 6.8 and (6.9), pp. 172–173](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=175) (half-line reflection).
- Kinnunen, [§6.3, p. 175](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=178) (normalized means); [§6.4, pp. 177–179](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=180) (weighted data, the two cases in the last display on p. 178, and the three-dimensional sphere area).
