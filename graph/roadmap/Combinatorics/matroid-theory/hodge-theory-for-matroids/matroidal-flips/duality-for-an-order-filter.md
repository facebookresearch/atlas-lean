# Poincaré duality for the Chow ring of an order filter

Let $M$ be a loopless matroid of rank $r+1$ on a finite nonempty set $E$, and let $P$ be an order filter of its nonempty proper flats. For every integer $0\le q\le r$, multiplication induces an isomorphism of abelian groups

$$
A^{r-q}(M,P)\longrightarrow\operatorname{Hom}_{\mathbb Z}(A^q(M,P),A^r(M,P)),\qquad b\longmapsto(a\mapsto ab).
$$

The graded groups $A^q(M,P)$ are torsion free.

## Expansion

Expand the simultaneous induction on rank and filter size. Separate the Gysin maps (Proposition 6.8, pp. 415–416), top-degree isomorphism (Proposition 6.17, pp. 420–421), product and pairing computations (Lemmas 6.20–6.21, pp. 421–422) and the direct sum in Theorem 6.18. Use the duality hypotheses only for the smaller filter and contraction.

## Depends on

- [Chow ring of a matroid with an order filter](chow-ring-of-an-order-filter.md)

## Proof depends on

- [Matroidal flip at a maximal missing flat](matroidal-flip.md)
- [Pullback across a matroidal flip](pullback-across-a-matroidal-flip.md)
- [Degree isomorphism for a matroid with an order filter](top-degree-of-an-order-filter.md)
- [Vanishing above the top degree for an order filter](vanishing-above-the-matroid-top-degree.md): the multiplication pairing covers complementary degrees, while the higher pieces vanish separately.

## Sources

- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n2-p01-p.pdf), Annals of Mathematics 188 (2018), 381–452, Theorems 6.18–6.19 and their simultaneous proof, pp. 421–423; Proposition 6.2, p. 412 (vanishing above degree $r$).
