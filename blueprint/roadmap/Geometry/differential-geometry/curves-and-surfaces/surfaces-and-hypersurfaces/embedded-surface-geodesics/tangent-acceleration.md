# Testing acceleration in the tangent plane

Equip a smooth embedded surface $S\subset\mathbb R^3$ with the Euclidean inner product on each tangent plane. The derivative of a tangent vector field along a curve need not itself be tangent: even a particle travelling freely on $S$ may accelerate in the ambient space. The test for free motion uses the tangent part, with the clock included in the data of the path.

## Expansion

- Write $P_p$ for orthogonal projection to $T_pS$. For a differentiable tangent field $Y$ along a smooth path $c$, the induced covariant derivative is $D_tY=P_{c(t)}Y'$. Indeed projection preserves the product rule for the tangent inner product; projecting ambient derivatives of two surface fields also preserves their bracket in the torsion identity. Thus it gives the metric, torsion-free connection.
- An affinely parametrised $C^2$ curve on an interval is geodesic exactly when $P_c c''=0$. This condition is pointwise and makes no assumption about extending the interval or choosing a global unit normal.
- In a regular defining equation $F=0$, a geodesic satisfies $c''=-D^2F(c)[c',c']\,\nabla F(c)/|\nabla F(c)|^2$. Differentiating $F(c)=0$ twice determines the normal component of acceleration for *every* surface curve; on a geodesic it determines the entire vector.
- The speed on a connected geodesic interval is constant, since $(|c'|^2)'=2\langle c'',c'\rangle=0$. Zero speed at one time gives the constant path; there is no need to divide by speed.
- For a $C^2$ change of clock $t=h(s)$ on a geodesic, the new tangential acceleration is $h''(s)c'(h(s))$. Exactly the affine clocks preserve the equation on a nonconstant geodesic; a constant path satisfies it for every clock.

## A transverse field along a closed geodesic

Consider the surface with horizontal sections the ellipses

$$
f(\theta,t)=((1+t^2)\cos\theta,\sin\theta,t).
$$

The angle is taken modulo $2\pi$: the height recovers $t$, and dividing the first coordinate by $1+t^2$ recovers the first coordinate of the unit circle. The angular derivative never vanishes and the height derivative has last component one. These observations give a smooth embedded cylinder, not a surface of revolution about the vertical axis.

At its circular waist $t=0$ the coordinate vectors are $A=(-\sin\theta,\cos\theta,0)$ and $B=(0,0,1)$. They form an orthonormal frame with unit normal $n=(\cos\theta,\sin\theta,0)$. There, $f_{\theta\theta}=-n$, $f_{\theta t}=0$ and $f_{tt}=(2\cos\theta,0,0)$. Projecting these three vectors onto the frame gives, **at the waist**,

$$
\nabla_{\partial_\theta}\partial_\theta=0,\qquad
\nabla_{\partial_\theta}\partial_t=\nabla_{\partial_t}\partial_\theta=0,\qquad
\nabla_{\partial_t}\partial_t=-2\sin\theta\cos\theta\,A.
$$

Thus the waist is a unit-speed closed geodesic and $B$ is parallel **along it**. But following the height coordinate through the same point, with the same initial vector $B$, usually gives a curve with nonzero tangential acceleration. At $\theta=\pi/4$ that acceleration is $-A$, perpendicular to $B$: even changing the speed cannot turn that coordinate curve into a geodesic there.

There is a separate shortest-path test for the waist. Every point of the surface has horizontal polar radius $\rho\ge1$. Project to the horizontal plane and then radially onto the unit circle. Along any piecewise smooth competitor, the projected angular speed $|\dot\varphi|$ is at most the surface speed, since the latter has square $\dot\rho^2+\rho^2\dot\varphi^2+\dot t^2$. The map fixes the waist, so the shorter waist arc realises the surface distance. Equality forces $\dot t=0$ on each smooth piece: between waist endpoints a minimiser cannot leave the waist. Opposite points have two shortest arcs; a full traversal is still a geodesic, but it is not shortest between its endpoints.

## Depends on

- [Regular local defining equations](../curvature-of-hypersurfaces/is-local-defining-function.md)
- [The metric, torsion-free connection](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Pointwise covariant differentiation along a curve](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.2.2 and §§2.2.4–2.3, pp. 90–97, and Theorem 2.27, p. 99 (symmetry and metric compatibility of the projected connection); §2.4.1, equations (2.37)–(2.39), p. 104 (projected derivative and decomposition of acceleration).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §8, Theorem 8.16 and Lemma 8.19, pp. 346–350 (equivalent local tests and affine speed).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15A, Lemma 15.2, p. 123. See also J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §16.1, Definition 16.4 and discussion, pp. 443–445.
- Frédéric Paulin, [*Groupes et géométries*, M2 AAG, 2026–27](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=358), E.69, p. 358 and solution sketch, pp. 368–369 (the cylinder and its projected derivatives at the waist). The shortest-arc comparison here follows by projecting to the unit circle.
