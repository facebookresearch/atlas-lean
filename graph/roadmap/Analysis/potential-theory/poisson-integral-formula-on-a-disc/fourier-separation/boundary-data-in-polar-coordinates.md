# Dirichlet boundary data in polar coordinates on the unit disc

Write $x=r\cos\theta$, $y=r\sin\theta$, with $r\ge0$ and $-\pi<\theta\le\pi$. A boundary datum $g$ on the unit circle prescribes the value $g(\theta)$ at $(\cos\theta,\sin\theta)$; as a function of the angle it repeats with period $2\pi$.

The Dirichlet problem for continuous $g$ asks for a real function $U$ continuous on the closed unit disc, satisfying $U_{xx}+U_{yy}=0$ throughout its interior and $U(\cos\theta,\sin\theta)=g(\theta)$ on the boundary. Its polar expression is $u(r,\theta)=U(r\cos\theta,r\sin\theta)$; at $r=0$ this denotes a single value independent of angle.

## Depends on

- [Open unit disc](../../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Closed Disc](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): here its center is the origin and its radius is one.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the interior solution attains the prescribed continuous boundary values.
- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the interior the function is twice continuously differentiable with zero Laplacian.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.10.1, equation (4.26), p. 264, and §4.10.2, pp. 265–266 (periodicity in the angle and finiteness at the center).
