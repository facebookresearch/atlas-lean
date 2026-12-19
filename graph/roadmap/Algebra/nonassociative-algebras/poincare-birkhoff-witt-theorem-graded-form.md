# Poincaré–Birkhoff–Witt theorem: the associated graded of the enveloping algebra is the symmetric algebra

Let $\mathfrak g$ be a Lie algebra over a field $k$. Filter its enveloping algebra $U(\mathfrak g)$ by $F_m U$, the span of products of at most $m$ canonical images of elements of $\mathfrak g$, including the empty product. Set $F_{-1}U=0$. Multiplication makes $\operatorname{gr}U=\bigoplus_{m\ge0}F_m U/F_{m-1}U$ a graded algebra. Write $S(\mathfrak g)$ for the symmetric algebra of the underlying vector space, graded by degree. The map sending $x\in\mathfrak g$ to the class of its canonical image in $F_1 U/F_0 U$ induces a graded $k$-algebra isomorphism $S(\mathfrak g)\to\operatorname{gr}U$. This does not assume that the canonical map into $U$ is injective.

## Depends on

- [Universal enveloping algebra of a Lie algebra](universal-enveloping-algebra.md), for $U(\mathfrak{g})$

## Proof depends on

See Expansion for the ordered-reduction lemma.

## Expansion

The degree-one symbols commute because the commutator of two degree-one generators has filtration degree at most one. They generate the graded algebra. For injectivity, Etingof constructs a linear map from the tensor algebra to the symmetric algebra that sends ordered basis monomials to their ordinary monomials and kills the enveloping ideal (Lemma 13.11). The map preserves the degree filtration and its top-degree term is the commutative monomial. A good expansion separates that normalization lemma and its independence of adjacent-swap order, including the Jacobi identity for the braid relation and the repeated-letter case. This avoids assuming the basis theorem, which follows from the graded theorem.

## Sources

- P. Etingof, "Lie groups and Lie algebras", lecture notes, arXiv:2201.09397; read in version 3, <https://arxiv.org/abs/2201.09397v3> (§13.1, Theorem 13.1, with the map $\varphi$ from Example 12.8 and Lemma 13.11 and the proof in §13.2).
