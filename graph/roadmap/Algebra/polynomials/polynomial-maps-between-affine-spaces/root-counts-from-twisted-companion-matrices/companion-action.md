# Companion matrices acting on right remainders

Let $q$ be a prime power, $n\ge 1$ and $E=\mathbb F_{q^n}$. Let $\sigma$ be an automorphism of $E$ with fixed field $\mathbb F_q$. Take $L(x)=\sum_{i=0}^d a_i x^{\sigma^i}$ with $d\ge 1$, $a_i\in E$ and $a_0a_d\ne 0$. Work with finite formal sums of terms $b x^{\sigma^i}$ under composition $\circ$, not their values as functions on $E$. Write $x^{\sigma^0}=x$. For $b,c\in E$ and nonnegative integers $i,j$ the product of terms is

$$
(bx^{\sigma^i})\circ(cx^{\sigma^j})=b\sigma^i(c)x^{\sigma^{i+j}}.
$$

Write $V$ for the $E$-space with ordered basis $x,x^\sigma,\ldots,x^{\sigma^{d-1}}$. For a formal linearized polynomial $H$, its right remainder $R$ modulo $L$ is the unique element of $V$ with $H=Q\circ L+R$ for some linearized polynomial $Q$.

Let $C_L$ have ones on the subdiagonal, last column $-(a_0,\ldots,a_{d-1})^{\mathsf T}/a_d$ and zeros elsewhere. Put $A_L=C_L\sigma(C_L)\cdots\sigma^{n-1}(C_L)$ with entrywise conjugation. The two maps on $V$ given by

$$
\psi(M)=(x^\sigma\circ M)\bmod_r L,\qquad
\phi(M)=(x^{\sigma^n}\circ M)\bmod_r L
$$

have the following coordinate descriptions: on coefficient columns $v\in E^d$, $\psi$ acts by $v\mapsto C_L\sigma(v)$ and $\phi=\psi^n$ acts by $v\mapsto A_L v$. Thus $\psi$ is $\sigma$-semilinear (additive, with $\psi(bM)=\sigma(b)\psi(M)$ for $b\in E$), and $\phi$ is $E$-linear.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [the cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Linear maps](../../../modules/linear-map.md) and [finite-dimensional vector spaces](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The linearized polynomial with its coefficient list](linearized-map.md) and [the ordered product of conjugate companion matrices](companion-product.md)
- [Right division in a skew-polynomial ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), part 2, for the remainder convention.
- [Skew polynomials](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md) with zero derivation, and [their twisted convolution product](../../../associative-algebras/embedding-domains-in-skew-fields/skew-polynomial-arithmetic-and-fractions/twisted-convolution.md), for formal composition.

## Proof depends on

- [Right division in a skew-polynomial ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), part 2, for existence and uniqueness of the remainder.
- [Multiplication of skew monomials](../../../associative-algebras/embedding-domains-in-skew-fields/skew-polynomial-arithmetic-and-fractions/monomial-products.md), for the basis calculation in Proposition 2.
- [The cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md), for the action of $\sigma^n$ on coefficients.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–5, especially Remark 1 and Proposition 1(ii), for the ring, degrees and right remainders; §2.3, equation (2), p. 7, and Proposition 2 and its proof, p. 8, for both maps.
- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (2019), §2, Definition 2.6, p. 4, and Theorem 2.8(a), p. 5.
