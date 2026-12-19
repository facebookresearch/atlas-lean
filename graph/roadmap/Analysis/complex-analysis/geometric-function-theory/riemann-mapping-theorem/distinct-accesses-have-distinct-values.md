# Distinct accesses have distinct Riemann map values

For a bounded simply connected domain $\Omega\subseteq\mathbb C$ and a conformal bijection $f:\Omega\to\mathbb D$, the boundary values on two distinct accesses are distinct. An access records an interior approach curve to a boundary point up to the condition that tails can be joined inside arbitrarily small neighborhoods of that point in the domain. Its value is the limit along any representative. Distinct accesses may reach the same Euclidean endpoint; the conclusion concerns their values on the unit circle.

## Depends on

- [Boundary values of a Riemann map along an access](boundary-values-along-an-access.md)
- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Open unit disc](unit-disk.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Connected components of a planar set](../../zeros-of-polynomials/lemniscates-of-polynomials/convexity-of-lemniscate-components-erdos-problem/components-in.md)

## Proof depends on

- [Jordan Curve](../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Boundary values of a Riemann map along an access](boundary-values-along-an-access.md): each access has a definite limit. As in the proof on p. 22, choose simple representatives starting at the same interior point and otherwise disjoint in the domain. If their unit-circle limits coincide, the closures of their images then form a Jordan curve and bound a region inside the disc.

## Expansion

- Prove that if $f$ has the same limit $\omega\in\partial\mathbb D$ along representatives of two distinct accesses, then representatives $\gamma,\gamma'$ of these accesses can be chosen to start at one interior point and to have no other common point (stated without proof in Beliaev, 2015, §2.6, proof of Theorem 2.6.3, p. 22).
- Prove that for such $\gamma,\gamma'$ the images $f(\gamma)$ and $f(\gamma')$ together form a Jordan curve whose only common point with the unit circle is $\omega$ and which bounds a subdomain $D$ of $\mathbb D$ (stated without proof in Beliaev, 2015, §2.6, proof of Theorem 2.6.3, p. 22).
- Prove that a bounded analytic function on a domain bounded by a Jordan curve, continuous on the boundary except at one point $\zeta_0$ and with limits $\alpha$ and $\beta$ along the two boundary arcs determined by $\zeta_0$ and another boundary point, has $\alpha=\beta$ and is continuous at $\zeta_0$ (used without proof in Beliaev, 2015, §2.6, Theorem 2.6.5 (Lindelöf), p. 21, citing Nevanlinna and Paatero, *Introduction to complex analysis*, 1969, Section 11.21).
- Prove that $f^{-1}$ restricted to $D$ is continuous at $\omega$ (Beliaev, 2015, §2.6, proof of Theorem 2.6.3, p. 22).
- Prove that $\gamma$ and $\gamma'$ end at the same boundary point $\zeta$ (stated without proof in Beliaev, 2015, §2.6, proof of Theorem 2.6.3, p. 22).
- Prove that for every sufficiently small $\delta>0$ some arc of the circle $|w-\omega|=\delta$ lying in $D$ joins a point of $f(\gamma)$ to a point of $f(\gamma')$ (stated without proof in Beliaev, 2015, §2.6, proof of Theorem 2.6.3, pp. 22–23).
- Prove that if $r_0>0$ is so small that the tails of $\gamma$ and $\gamma'$ lie in distinct components of $\Omega\cap B(\zeta,r_0)$, then every curve in $\Omega$ joining a point of one tail to a point of the other leaves $B(\zeta,r_0)$ (stated without proof in Beliaev, 2015, §2.6, proof of Theorem 2.6.3, p. 23).

## Sources

- D. Beliaev, [*Conformal Maps and Geometry*](https://people.maths.ox.ac.uk/belyaev/TCC/lecture_notes.pdf#page=19), June 8, 2015, §2.6, separation assertion of Theorem 2.6.3, p. 19, proof pp. 22–23, invoking Theorem 2.6.5, p. 21; see Definition 2.6.2, p. 18.
