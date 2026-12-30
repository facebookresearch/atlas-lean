# Chow form of a projective variety in characteristic zero

Let $k$ be a field of characteristic zero, $N \ge 1$, and let $V \subset \mathbb P^N_k$ be an integral closed subscheme of dimension $r$. Its *degree* $\delta$ is the number of points in which $V$, over an algebraic closure, meets $r$ general hyperplanes. Let $u_0, \dots, u_r$ be blocks of $N + 1$ variables each, $u_i = (u_{i0}, \dots, u_{iN})$. For a vector $h$ with $N + 1$ entries write $\langle h, x \rangle = \sum_j h_j x_j$.

1. There is an irreducible polynomial $F_V \in k[u_0, \dots, u_r]$ such that for every algebraically closed field $K$ that contains $k$ and all $h_0, \dots, h_r \in K^{N+1}$

    $$
    F_V(h_0, \dots, h_r) = 0 \iff \text{there is an } x \in V(K) \text{ with } \langle h_i, x \rangle = 0 \text{ for all } i .
    $$

    It is unique up to a factor in $k^\times$, and is called the *Chow form* of $V$.
2. $F_V$ is homogeneous of degree $\delta$ in each block $u_i$. If the first $r$ blocks are generic, that is, over an algebraic closure $L$ of $k(u_0, \dots, u_{r-1})$, the scheme $V \cap \{ \langle u_0, x \rangle = \dots = \langle u_{r-1}, x \rangle = 0 \}$ consists of $\delta$ reduced points $p_1, \dots, p_\delta$, and

    $$
    F_V(u_0, \dots, u_{r-1}, w) = c \prod_{j=1}^{\delta} \langle w, p_j \rangle , \qquad c \in L^\times .
    $$

3. $V$ is determined by $F_V$: a point $x \in \mathbb P^N(K)$ is in $V$ if and only if $F_V(h_0, \dots, h_r) = 0$ for all $h_0, \dots, h_r \in K^{N+1}$ with $\langle h_i, x \rangle = 0$ for all $i$.

It is not assumed that $V$ is geometrically integral. For example, the Chow form of a closed point of $\mathbb P^1_k$ is the norm of a linear form over the residue field.

## Depends on

None.

## Proof depends on

- [Polynomial rings in any set of variables over a unique factorization domain are unique factorization domains](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomials-in-several-variables-over-a-field.md)
- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/gauss-lemma-factorization.md)
- [Theorem on the dimension of fibres](../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies-proof/dimension-of-fibres.md)
- [Separability of irreducibles in characteristic zero](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md)

## Expansion

A good expansion studies the variety of the pairs of a point $x$ of $V$ and $r + 1$ hyperplanes through $x$, and its image in the space of the $(r+1)$-tuples of hyperplanes.

## Related topics

- [Universal homogeneous resultant of n+1 forms in n+1 variables](homogeneous-resultant/README.md)

## Sources

- J.-B. Bost, H. Gillet and C. Soulé, "Heights of projective varieties and positive Green forms", *J. Amer. Math. Soc.* 7 (1994), 903–1027, <https://doi.org/10.1090/S0894-0347-1994-1260106-X>, 4.3.1, Lemma 4.3.1 and its proof, for the existence, the multidegree and the uniqueness for geometrically prime ideals, and §4.3.2 (ii), p. 976, for the characterization by common points with hyperplanes over fields of characteristic zero (not read; unverified).
- T. Krick, L. M. Pardo and M. Sombra, "Sharp estimates for the arithmetic Nullstellensatz", arXiv:math/9911094v1, <https://arxiv.org/abs/math/9911094v1>, Section 1.2.2 (not read; unverified), for item 1 and the degree in each block for an irreducible variety over a field that need not be algebraically closed.

The factorization over the generic linear section in item 2, and item 3, are derived here.
