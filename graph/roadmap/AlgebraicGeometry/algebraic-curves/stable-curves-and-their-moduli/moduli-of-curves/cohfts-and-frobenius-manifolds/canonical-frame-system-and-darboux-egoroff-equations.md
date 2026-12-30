# Compatibility of the linear system in canonical frames and the Darboux–Egoroff equations

Let $N \ge 2$ and let $W \subset \mathbb C^N$ be an open set on which the coordinates $u_1, \dots, u_N$ have pairwise different values. Let $\Gamma = (\gamma_{ab})$ be a matrix of holomorphic functions on $W$ with $\gamma_{aa} = 0$. Put $U = \operatorname{diag}(u_1, \dots, u_N)$, let $E_i$ be the $i$-th elementary diagonal matrix, and

$$
V = [\Gamma, U] , \qquad V_i = [\Gamma, E_i] \qquad (i = 1, \dots, N) .
$$

Write $\partial_i$ for $\partial / \partial u_i$. The following are equivalent.

1. The linear system

    $$
    \frac{\partial Y}{\partial z} = \Bigl( U + \frac{V}{z} \Bigr) Y , \qquad \partial_i Y = (z E_i + V_i) Y \qquad (i = 1, \dots, N)
    $$

    on $W \times \mathbb C^*$ is compatible, that is, the connection that it defines is flat.
2. $\partial_i V = [V_i, V]$ for all $i$.
3. For all pairwise different $a, b, c$

    $$
    \partial_c \gamma_{ab} = \gamma_{ac} \gamma_{cb} ,
    $$

    and for all $a \ne b$

    $$
    \sum_{c=1}^N \partial_c \gamma_{ab} = 0 , \qquad \sum_{c=1}^N u_c \, \partial_c \gamma_{ab} = - \gamma_{ab} .
    $$

If $\Gamma$ is symmetric, then $V$ is skew-symmetric and the equations in item 3 are the [Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md) for the rotation coefficients of a semisimple Frobenius manifold in canonical coordinates. The symmetry is not needed for the equivalence.

## Depends on

- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md), for the Darboux–Egoroff equations

## Proof depends on

- [Mixed curvature controls the canonical frame system](mixed-curvature-controls-the-canonical-frame-system.md)
- [Two moments of the canonical frame residuals](two-moments-of-the-canonical-frame-residuals.md)
- A connection in commuting coordinates is flat exactly when all its coordinate covariant derivatives commute. Transposition reverses a matrix product.

## Expansion

Check the signs of the coordinate operators against the source. Mixed curvature gives the matrix equations, which also force the remaining curvature to vanish. For each off-diagonal entry apply the two moment identities to recover the scalar equations in both directions. Symmetry enters only in the final interpretation: transposing the commutator of the two symmetric matrices $\Gamma$ and $U$ gives its negative.

## Sources

- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, Springer, 1999, <https://doi.org/10.1007/978-1-4612-1532-5_6>, §4 (not read; unverified), for the system and its compatibility.

The form given here and its proof are derived here.
