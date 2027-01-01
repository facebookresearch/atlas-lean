# Determinant of the twisted companion product

Let $q$ be a prime power, $n\ge 1$, $E=\mathbb F_{q^n}$ and $\sigma$ an automorphism of $E$ with fixed field $\mathbb F_q$. Write $N(u)=\prod_{j=0}^{n-1}\sigma^j(u)$ for the norm from $E$ to $\mathbb F_q$, with $\sigma^0$ the identity.

Let $L(x)=\sum_{i=0}^d a_i\sigma^i(x)$, where $d\ge 1$, $a_i\in E$ and $a_0a_d\ne 0$. Let $C_L$ be the $d\times d$ companion matrix with subdiagonal ones, last column $-(a_0,\ldots,a_{d-1})^{\mathsf T}/a_d$ and zeros elsewhere. Form $A_L$ by multiplying the entrywise conjugates $\sigma^j(C_L)$ from left to right for $j=0,\ldots,n-1$. Then, viewing elements of $\mathbb F_q$ in $E$,

$$
\det A_L=N(\det C_L)=N\!\left((-1)^d\frac{a_0}{a_d}\right).
$$

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [the cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md)
- [The ordered product of conjugate companion matrices](companion-product.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md) and [the determinant in matrix coordinates](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)

## Proof depends on

- Multiplicativity of the determinant and its compatibility with an automorphism applied to every entry (`Matrix.det_mul` and `RingEquiv.map_det`).

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, and §2.3, equation (2), p. 7, for the setup; §2.3, Remark 5, p. 9, for the determinant identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Matrix.det_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140) and [RingEquiv.map_det](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L330-L332).
