# The adjugate of a linearized polynomial with one-dimensional kernel

Let $q$ be a prime power, let $n\ge1$, and put $E=\mathbb F_{q^n}$. Consider the $\mathbb F_q$-linear endomorphism of $E$ given by

$$L(X)=\sum_{i=0}^{n-1}a_i X^{q^i},\qquad a_i\in E.$$

Its Dickson matrix $D_L$ has entries $(D_L)_{ij}=a_{(j-i)\bmod n}^{\,q^i}$ for $0\le i,j<n$. Define $L^\star$ as the linearized polynomial whose Dickson matrix is $\operatorname{adj}(D_L)$, the transpose of the matrix of signed cofactors. Thus the coefficient of $X^{q^i}$ in $L^\star$ is the cofactor in row $i$, column $0$ of $D_L$. As maps on $E$, the two compositions satisfy

$$L\circ L^\star=L^\star\circ L=(\det_{\mathbb F_q}L)\,\mathrm{id}_E.$$

If $L$ has rank $n-1$ over $\mathbb F_q$, then $L^\star$ has rank $1$ over $\mathbb F_q$ and

$$\ker L^\star=\operatorname{im} L,\qquad \operatorname{im}L^\star=\ker L.$$

These are equalities of $\mathbb F_q$-subspaces of $E$. The kernel consists of the elements of $E$ sent to zero, not all roots in an algebraic closure.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the finite fields in the statement.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §4 for the $q$-power Frobenius on $E$ over $\mathbb F_q$.
- [Linear map](../../../modules/linear-map.md) and [Range of a linear map as a subspace of its target](../../../modules/range-linear-map.md), for the endomorphism on $E$ and its rank, the dimension of its image over $\mathbb F_q$.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), taken over $\mathbb F_q$ in the composition identity.

## Proof depends on

- Wu–Liu, Proposition 4.3 and Theorem 4.12: the rank of a linearized map over $\mathbb F_q$ equals the rank of its Dickson matrix over $E$, and the adjugate of a Dickson matrix is again a Dickson matrix. Proposition 4.14 uses the rank-one adjugate of a matrix of rank $n-1$.
- [Evaluation respects composition](../comp-aeval.md), to interpret the vanishing compositions in (11) as inclusions between the images and kernels of the two maps.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), in its finite-dimensional form over $\mathbb F_q$ for the dimension comparisons. The linked page states the real or complex case; the same basis argument works over $\mathbb F_q$.

## Expansion

Use (11) at determinant zero for both inclusions. Compare dimensions over the base field after obtaining the rank of $L^\star$ from the matrix adjugate, as in the proof of Proposition 4.14.

## Sources

- Baofeng Wu and Zhuojun Liu, [*Linearized polynomials over finite fields revisited*](https://doi.org/10.1016/j.ffa.2013.03.003), *Finite Fields and Their Applications* **22** (2013), 79–100. Locators refer to [arXiv:1211.5475v1](https://arxiv.org/pdf/1211.5475v1): equation (2), p. 2, for polynomial maps on $E$; §4, p. 9, for the Dickson matrix; Proposition 4.3, pp. 11–12, for rank and determinant; Theorem 4.12, Definition 4.13 and equation (11), p. 15; Proposition 4.14, p. 16, for the conclusion.
