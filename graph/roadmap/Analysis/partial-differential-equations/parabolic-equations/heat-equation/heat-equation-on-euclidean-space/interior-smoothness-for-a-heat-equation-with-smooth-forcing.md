# Interior smoothness for a heat equation with smooth forcing

Let $\Omega$ be an open space-time domain in $\mathbb R_t\times\mathbb R_x$, and let $k>0$ be constant. Suppose $u$ solves the inhomogeneous heat equation classically on $\Omega$:

$$\partial_tu-k\partial_x^2u=f.$$

If $f$ is jointly $C^\infty$ on $\Omega$, then so is $u$: every mixed derivative in space and time exists and is continuous there. This is local regularity of any such solution, not regularity of an initial or lateral boundary trace. No bound at spatial infinity or prescribed initial data are needed.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth on the open set means continuously differentiable there to every finite order.
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the time derivative holds the spatial variable fixed.
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): a classical solution has continuous derivatives through order two in space and order one in time.

## Proof depends on

- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): for a local verification, take a smooth cutoff $\chi$ equal to one near the chosen point and supported in a cylinder compactly contained in $\Omega$.
- [Heat-kernel representation on a bounded cylinder](final-time-heat-formula-with-outward-boundary-flux.md): apply the cylinder formula, rescaled to diffusivity $k$, to $\chi u$. Its bottom and lateral terms vanish. Of the two parts of its source, $\chi f$ is smooth with compact support, and $(\chi_t-k\chi_{xx})u-2k\chi_xu_x$ is supported away from the point.
- [Fundamental solution of the heat equation](../heat-kernel.md): use the positive-time Gaussian and extend it by zero for negative time. Away from the space-time origin this extension is smooth: at a nonzero spatial separation the Gaussian exponential dominates every inverse power of the time lag.
- [Uniform bound on $r^m$ by a multiple of $e^{cr}$ for $r\ge0$, $m\in\mathbb N$ and $c>0$](../../../../inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/exists-nat-pow-le-mul-exp.md)
- [Positivity of the heat kernel at positive times](../heat-kernel-pos.md)
- [Spatial integrability of the heat kernel at positive times](../integrable-heat-kernel.md)
- [Unit spatial mass of the heat kernel at positive times](../integral-heat-kernel.md)
- [Fubini’s formula for integrable functions of space and time](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fréchet derivative criterion for $C^{n+1}$ regularity on open sets](../../../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): in the convolution with $\chi f$, translate derivatives onto the smooth compact source. In the separated term differentiate the smooth kernel instead. On a smaller cylinder these bounds apply to every derivative order.

## Expansion

Attach the smoothness of the one-dimensional heat kernel extended by zero to nonpositive times, jointly in $(t,x)$ on $\mathbb R^2\setminus\{(0,0)\}$, with all derivatives tending to zero as $t\downarrow0$ at fixed $x\ne0$; Ivrii defers the proof of Theorem 3.1.5 (p. 105).

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=115), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18), p. 104, and Theorem 3.1.5, p. 105. Ivrii states the interior result there and defers its proof; the cutoff argument indicated above is an independent verification.
