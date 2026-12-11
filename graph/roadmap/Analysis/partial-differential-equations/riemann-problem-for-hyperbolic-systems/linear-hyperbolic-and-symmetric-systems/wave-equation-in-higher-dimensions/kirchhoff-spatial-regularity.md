# Spatial regularity of the three-dimensional Kirchhoff evolution

Consider the unit-speed free wave on $\mathbb R^3$, with real initial displacement $g\in C^2(\mathbb R^3)$ and velocity $h\in C^1(\mathbb R^3)$. Write $M_t f(x)$ for the normalized surface average of $f$ over the sphere centered at $x$ of radius $t$. At positive times let $u$ be the field given by Kirchhoff's expression $u(x,t)=\partial_t(tM_tg(x))+tM_th(x)$.

For each fixed $t>0$, the spatial profile $x\mapsto u(x,t)$ belongs to $C^1(\mathbb R^3)$. These hypotheses do not in general give a $C^2$ spatial profile at positive time. In particular the statement is about regularity of the field defined by the formula; it does not assume that this field is already a classical second-order solution.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spherical mean](spherical-mean.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md): use the spherical expression, not the classical existence conclusion for data one derivative smoother. On the fixed unit sphere its integrand contains the displacement, its first spatial derivatives, and the velocity.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): one spatial differentiation of that integrand uses at most two derivatives of the displacement and one of the velocity. Near each observation point these continuous derivatives are bounded on the compact set of translated spheres. For $x$ tending to a fixed center, the differentiated integrands also converge pointwise in the sphere variable. The same local bound is integrable on the unit sphere, so dominated convergence makes the resulting spatial derivative continuous.

## Expansion

Attach a verification that a second spatial derivative can fail at a focus under the hypotheses of Kinnunen, Remark 6.17(3), pp. 180–181.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.4, equation (6.16) and Remark 6.17(3), p. 180](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=183), [conclusion of the remark, p. 181](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=184). Kinnunen says that (6.16) guarantees only spatial $C^1$ for these data and attributes the loss to focusing; the remark does not construct data for which a second derivative fails. The focusing profile in the PR description is an independent check.
