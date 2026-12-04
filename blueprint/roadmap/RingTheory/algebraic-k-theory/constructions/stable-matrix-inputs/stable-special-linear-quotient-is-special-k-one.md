# The stable special-linear quotient is the determinant kernel

For a commutative ring $A$, let $SL(A)=\operatorname*{colim}_n SL_n(A)$ under block stabilization. The stable class map induces a group isomorphism $SL(A)/E(A)\simeq SK_1(A)$, where $E(A)$ is the stable elementary subgroup and $SK_1(A)$ is the determinant kernel in classical $K_1(A)$.

## Proof sketch

Whitehead's lemma gives $K_1(A)=GL(A)/E(A)$. Every elementary matrix has determinant $1$. The finite special-linear image/kernel identity shows that the stable determinant kernel is $SL(A)$ and that every determinant-one K1 class has a representative in this subgroup. The restricted class map has kernel exactly $E(A)$, so its induced quotient map is bijective and respects multiplication.

## Depends on

- [Special K1 of a commutative ring](special-k-one-of-commutative-ring.md)
- [The first algebraic K-group of a ring](../ring-k-one.md)

## Proof depends on

- [Whitehead’s lemma for the stable elementary group](../whitehead-lemma.md)
- [The special-linear image is the determinant kernel](../../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/special-linear-image-is-determinant-kernel.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §4, the stable SL/E definition of SK1, printed p.97, compared explicitly with the determinant-kernel model.
- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked source](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), III Definition 1.1 and Example 1.1.1, with Whitehead's Lemma 1.3.3.
