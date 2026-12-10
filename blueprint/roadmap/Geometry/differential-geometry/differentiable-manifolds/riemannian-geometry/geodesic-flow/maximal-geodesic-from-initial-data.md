# Maximal geodesics and smooth dependence on initial data

Let $M$ be a finite-dimensional, Hausdorff, second-countable smooth real manifold without boundary. Give it a smooth Riemannian metric and use its Levi–Civita connection. For every $z=(p,v)\in TM$ there is a unique maximal geodesic $\gamma_z:J_z\to M$ with $J_z$ an open interval containing zero, $\gamma_z(0)=p$ and $\dot\gamma_z(0)=v$. Here a geodesic is an affinely parametrised $C^2$ curve whose velocity has zero covariant derivative at each time in $J_z$; its velocity lift is $(\gamma_z,\dot\gamma_z)$. Maximality means that any other solution on an open interval containing zero with those initial data is its restriction. Moreover,

$$\Omega=\{(t,z)\in\mathbb R\times TM:t\in J_z\}$$

is open, and $(t,z)\mapsto (\gamma_z(t),\dot\gamma_z(t))$ is smooth on $\Omega$. The interval need not be the real line.

## Proof

Use position and velocity coordinates $(x,u)$ on the tangent bundle. The geodesic equation becomes a first-order system with vector field $(u,-\Gamma_x(u,u))$. In fact the first component forces $u=\dot x$, and the second is precisely $D_t\dot x=0$ in this chart. To see the pointwise metric test, differentiate $g(\dot\gamma,W\circ\gamma)$ for a test field $W$ differentiable at the point in question. By compatibility, subtracting $g(\dot\gamma,\nabla_{\dot\gamma}W)$ leaves $g(D_t\dot\gamma,W)$. Local frame fields provide tests with values spanning the fibre (only their germs matter). Thus the tests detect exactly zero acceleration for a twice differentiable curve. Under a change of coordinates $y=f(x)$ the velocity becomes $Df(x)u$ and its derivative gains $D^2f(x)[u,u]$; this is the inhomogeneous term in the transformation of the connection coefficients. Thus these local systems describe one smooth vector field, the geodesic spray.

The smooth local flow theorem for this field gives solutions on a common time interval for data in a neighbourhood, smoothly in **both** arguments. Uniqueness makes any two trajectories starting at $z$ agree on the intersection of their intervals. Their union is an interval through zero; pasting the trajectories gives the maximal one. Fix a time in it. Subdivide the compact time segment between zero and that time into finitely many steps lying in local flow boxes along this trajectory. Shrink the initial neighbourhood successively so that each step ends in the next box, using continuity of the previous steps; allow the final step's time to vary. The resulting composition is defined on a neighbourhood of the chosen pair $(t,z)$, is smooth, and is the maximal evolution there by uniqueness. This proves joint smoothness and openness, including for negative time.

## Depends on

- [Covariant derivative along a curve at a time](../covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Proof depends on

- [Smoothness of the canonical Levi–Civita connection](../levi-civita-connection/cont-mdiff-covariant-derivative-levi-civ.md)
- [Metric compatibility of this connection](../levi-civita-connection/canonical-connection-laws.md)

## Expansion

Separate the intrinsic spray and its velocity-lift equivalence from the smooth local flow theorem used above. The latter needs differentiability in the initial state (already the first derivative solves a linear variational equation), not merely uniqueness or smoothness of each trajectory in time. Then glue on overlaps and carry a neighbourhood of the initial data across a finite segment of the maximal solution.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Theorem 10.8, Proposition 10.9 and Definition 10.11 (pp. 303–304); Propositions 16.1–16.3 and Definition 16.5 (pp. 444–446).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011 author manuscript, Theorems 1.52 and 1.54 and §2.4.3, equation (2.41), for embedded manifolds with induced metric.
- [Tau Ceti, Hopf–Rinow roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/HopfRinow/README.md#layer-1-the-geodesic-equation-the-flow-and-the-exponential-map), layer 1.
