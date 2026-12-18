# Steepness of an integrable Hamiltonian

Let $U$ be a nonempty open subset of $\mathbb R^n$, $n\ge 2$. Write $\omega=\nabla h$ for the frequency map of a real $C^1$ function of the actions. Fix $r>0$ and take $h$ defined and $C^1$ on a neighborhood of all closed radius-$r$ balls centered in $U$. Use Euclidean norms and write $\Pi_L$ for orthogonal projection onto a linear subspace $L$.

Steepness on $U$ with indices $\alpha_j\ge 1$, coefficients $C_j>0$ ($1\le j<n$) and radius $r$ means that $\inf_{I\in U}\|\omega(I)\|>0$ and the following holds. At every $I\in U$, for every $j$-plane $L\subset\omega(I)^\perp$ and every $0<\xi\le r$,

$$
\max_{0\le\eta\le\xi}\ \min_{u\in L,\ \|u\|=\eta}
\|\Pi_L\omega(I+u)\|\ \ge C_j\xi^{\alpha_j}.
$$

The radius $\eta$ may depend on $I,L,\xi$. At that radius the bound has to hold in **every** direction in $L$.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Orthogonal complement](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Orthogonal projection](../../../Geometry/euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md) onto a linear subspace through the origin.

## Proof depends on

None.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=3), §1.B, (3), p. 3, and §1.C, p. 4, for the extension convention. [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x); locators refer to the authors’ arXiv version.
