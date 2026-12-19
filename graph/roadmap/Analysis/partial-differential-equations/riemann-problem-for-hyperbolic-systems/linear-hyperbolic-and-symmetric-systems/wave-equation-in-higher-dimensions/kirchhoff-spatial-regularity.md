# Spatial regularity of the three-dimensional Kirchhoff evolution

Consider the unit-speed free wave on $\mathbb R^3$, with real initial displacement $g\in C^2(\mathbb R^3)$ and velocity $h\in C^1(\mathbb R^3)$. Write $M_t f(x)$ for the normalized surface average of $f$ over the sphere centered at $x$ of radius $t$. At positive times let $u$ be the field given by Kirchhoff's expression $u(x,t)=\partial_t(tM_tg(x))+tM_th(x)$.

For each fixed $t>0$, the spatial profile $x\mapsto u(x,t)$ belongs to $C^1(\mathbb R^3)$. In particular the statement is about regularity of the field defined by the formula; it does not assume that this field is already a classical second-order solution.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spherical mean](spherical-mean.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity in the center of the differentiated spherical average.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiation in time and in the center under the unit-sphere integral.

## Remarks

The source's claims beyond the statement above. In Remark 6.17(3), pp. 180–181, Kinnunen notes that focusing can prevent the second spatial derivatives from existing for data of this regularity.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.4, equation (6.16) and Remark 6.17(3), p. 180](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=183), [conclusion of the remark, p. 181](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=184).
