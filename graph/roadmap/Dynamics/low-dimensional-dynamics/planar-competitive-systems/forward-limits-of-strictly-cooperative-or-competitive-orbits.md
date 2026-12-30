# Forward limits in strictly cooperative or strictly competitive planar systems

Let $M\subseteq\mathbb R^2$ be open and let $F=(f,g)$ be a $C^1$ vector field on $M$. Suppose that the two cross partial derivatives $\partial_y f$ and $\partial_x g$ are both positive everywhere on $M$, or both negative everywhere on $M$. Let $z(t)$ be any maximal solution of $\dot z=F(z)$ in $M$, with forward endpoint $T_+$. As $t$ approaches $T_+$, one of the following occurs:

- $z(t)$ converges to a point $p\in M$ with $F(p)=0$;
- $z(t)$ converges to a point of $\partial M$ in the plane;
- $z(t)$ tends to infinity, that is, $\|z(t)\|\to\infty$.

## Depends on

- [Strictly cooperative planar systems](strictly-cooperative-planar-vector-field.md)
- [Strictly competitive planar systems](strictly-competitive-planar-vector-field.md)
- [The Euclidean plane](../poincar-bendixson-theorem/plane.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Maximal MIntegral Curve](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mintegral-curve.md)
- [Maximal MIntegral Curve Domain](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mintegral-curve-domain.md)

## Proof depends on

- [Coordinate velocities change sign at most once](sign-changes-of-the-coordinate-velocities.md)
- [The limit of a solution is an equilibrium](../../smooth-dynamics/stability-of-equilibria/apply-eq-zero-of-tendsto.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Expansion

- Prove that, for $a\in\mathbb R$, $b\in\mathbb R\cup\{+\infty\}$ with $a<b$, and $h:(a,b)\to\mathbb R$ that is nondecreasing or nonincreasing on $(c,b)$ for some $c\in(a,b)$, the limit $\lim_{t\uparrow b}h(t)$ exists in $\mathbb R\cup\{-\infty,+\infty\}$ (used without proof in Teschl, 2012, Section 7.1, p. 214, end of the proof of Theorem 7.4).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=224), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.1, pp. 213–214, Theorem 7.4, (7.16)–(7.18) and proof; §6.2, pp. 188–190, (6.7), the maximal interval and the definition of a fixed point.

## Related topics

- [Planar competitive systems: bounded orbits converge to equilibria](exists-tendsto-of-competitive.md)
- [Planar competitive systems: no nonconstant periodic solutions](eq-of-periodic-of-competitive.md)
