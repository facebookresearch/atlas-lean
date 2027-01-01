# The stabilized commutant of right translations of the rank-two free group

Let $G=\mathbb F_2$ be the free group on two generators. On $H=\ell^2(\mathbb N\times G)$ over $\mathbb C$, set $(R_g\xi)(i,h)=\xi(i,hg)$ for $g,h\in G$, $i\in\mathbb N$ and $\xi\in H$. Let $M$ consist of the bounded linear operators on $H$ commuting with every $R_g$.

Write $J_i:\ell^2(G)\to H$ for inclusion in copy $i$. A bounded operator $T$ on $H$ belongs to $M$ if and only if

$$
J_i^*T J_j\in L(G)\qquad\text{for all }i,j\in\mathbb N,
$$

where $L(G)$ is the double commutant of the left translations $\lambda(g)\delta_h=\delta_{gh}$. In particular, if $E_m$ projects onto the first $m\ge 1$ copies, the block entries identify $E_m M E_m$ with the full matrix algebra $M_m(L(G))$.

## Depends on

- [Free group of a given finite rank](../isomorphism-of-free-group-factors/rank-free-group.md)
- [Square-summable complex functions](../isomorphism-of-free-group-factors/group-l2.md)
- [Unitary reindexing of coordinates](../isomorphism-of-free-group-factors/reindex-l2.md)
- [Group von Neumann algebra](tracial-group-factor-rigidity/group-von-neumann-algebra.md)
- [Compression by a projection](../isomorphism-of-free-group-factors/compression.md)

## Proof depends on

- [Cauchy–Schwarz](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for absolute convergence of matrix products.

## Expansion

First identify the right commutant on one copy by comparing the matrix entries of products with operators commuting with left translations. Then pass to blocks and restrict to the finite matrix corner.

## Sources

- The block characterization and finite corner identification are derived here from the two translation actions.
