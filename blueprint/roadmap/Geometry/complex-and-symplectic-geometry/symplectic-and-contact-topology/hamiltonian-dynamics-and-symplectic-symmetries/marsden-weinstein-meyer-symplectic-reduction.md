# Marsden–Weinstein–Meyer symplectic reduction theorem

When a Lie group acts freely and properly on a level set of an equivariant moment map, the orbit space inherits a unique reduced symplectic form pulling back to the restriction of the ambient form.

Let $(M, \omega, G, \mu)$ be a Hamiltonian $G$-manifold of dimension $2n$ with $G$-equivariant moment map $\mu : M \to \mathfrak g^*$, and let $\xi \in \mathfrak g^*$ be a point fixed by the coadjoint action of a closed stabilizer subgroup $G_\xi = \{g \in G : \operatorname{Ad}^*_g \xi = \xi\}$ (most commonly $\xi = 0$, where $G_0 = G$).

Assume that $G_\xi$ acts **freely and properly** on the level set $\mu^{-1}(\xi)$ (in particular $\mu^{-1}(\xi)$ is nonempty). Then:

1. $\xi$ is a regular value of $\mu$, so $\iota : \mu^{-1}(\xi) \hookrightarrow M$ is a smooth embedded submanifold of codimension $\dim G$, and for every $p \in \mu^{-1}(\xi)$ we have $T_p(\mu^{-1}(\xi)) = (T_p(G \cdot p))^\omega$.
2. The quotient $M_{\mathrm{red}} = \mu^{-1}(\xi) / G_\xi$ is a smooth Hausdorff manifold of dimension $\dim M - \dim G - \dim G_\xi$ (for $\xi = 0$, $\dim M - 2\dim G$) such that the projection $\pi : \mu^{-1}(\xi) \to M_{\mathrm{red}}$ is a principal $G_\xi$-bundle.
3. There exists a unique symplectic form $\omega_{\mathrm{red}}$ on $M_{\mathrm{red}}$ satisfying $\pi^* \omega_{\mathrm{red}} = \iota^* \omega$.
4. Every $G$-invariant smooth Hamiltonian $H : M \to \mathbb R$ descends to a smooth function $H_{\mathrm{red}} : M_{\mathrm{red}} \to \mathbb R$ whose Hamiltonian flow is the $\pi$-projection of the flow of $X_H$ restricted to $\mu^{-1}(\xi)$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Regular level sets are manifolds](../../../differential-topology/regular-level-sets/is-manifold.md)
- [Is Manifold quotient](../../../differential-topology/quotient-manifolds/is-manifold-quotient.md)

## Proof depends on

- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Regular level sets are manifolds](../../../differential-topology/regular-level-sets/is-manifold.md)
- [Is Manifold quotient](../../../differential-topology/quotient-manifolds/is-manifold-quotient.md)

## Sources

- J. Marsden and A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Rep. Math. Phys. 5 (1974), 121–130, Theorem 1, [doi:10.1016/0034-4877(74)90021-4](https://doi.org/10.1016/0034-4877(74)90021-4).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.4 (Marsden–Weinstein–Meyer symplectic quotient theorem).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), Theorem 23.1 (Marsden–Weinstein–Meyer theorem).
