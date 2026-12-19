# Vanishing one degree higher permits extension of a closed form from a hyperplane

Let $U\subseteq\mathbb C^n$ be open, $L$ a complex affine hyperplane, and $H^{p,q+1}_{\bar\partial}(U)=0$. For each smooth $\bar\partial$-closed $(p,q)$-form $\psi$ on $U\cap L$, there is a smooth $\bar\partial$-closed $(p,q)$-form $\Psi$ on all of $U$ whose tangential restriction is $\psi$. In particular, when $H^{0,1}_{\bar\partial}(U)=0$, each holomorphic function on $U\cap L$ extends holomorphically to $U$. The vanishing hypothesis is on the ambient open set.

## Depends on

- [Tangential restriction of a form to a complex affine hyperplane](tangential-restriction-to-a-complex-hyperplane.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): in coordinates $L=\{z_n=0\}$, separate the two relatively closed sets $U\cap L$ and the points of $U$ with $(z^{\prime},0)\notin U$ by a smooth cutoff $\chi$, equal to one near the former and zero near the latter.
- [Bar Deriv Along comp clm](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-comp-clm.md): for the coordinate projection $P(z',z_n)=z'$, the coefficients of $P^*\psi$ have the same tangential barred derivatives as on the slice and zero normal derivative. Thus $\bar\partial(P^*\psi)=0$ wherever the projection lands in the slice.
- [Leibniz rule for Wirtinger derivatives](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): applying the product rule to coefficients gives $\bar\partial(\chi P^*\psi)=\bar\partial\chi\wedge P^*\psi$. The correction form $-\bar\partial(\chi P^*\psi)/z_n$ extends smoothly by zero near $L$ and where $P^*\psi$ is undefined. It is closed since $\bar\partial^2=0$ and $1/z_n$ is holomorphic off $L$. Ambient vanishing gives a primitive $\eta$; then $\chi P^*\psi+z_n\eta$ is closed and restricts to $\psi$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.5, Theorem 4.5.3 and proof, pp. 147–148, including Figure 4.7. For the smooth cutoff on the open manifold $U$, see pinned Mathlib’s [smooth separation on neighborhoods of disjoint closed sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L509 "exists_contMDiffMap_zero_one_nhds_of_isClosed").
