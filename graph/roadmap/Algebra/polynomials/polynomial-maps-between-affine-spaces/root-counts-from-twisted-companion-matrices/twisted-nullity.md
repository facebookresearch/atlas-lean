# Nullity of a twist and the eigenspace at its norm

Let $q$ be a prime power, $n\ge 1$, $E=\mathbb F_{q^n}$ and $\sigma$ an automorphism of $E$ with fixed field $\mathbb F_q$. Fix $d\ge 1$ and $a_0,\ldots,a_d\in E$ with $a_0a_d\ne 0$. For $\alpha\in E^\times$ set $\alpha^{[i]}=\prod_{j=0}^{i-1}\sigma^j(\alpha)$ and $\lambda=N(\alpha)=\alpha^{[n]}\in\mathbb F_q^\times$. Start with $\sigma^0$ the identity and $\alpha^{[0]}=1$. On $E$ put

$$
L(x)=\sum_{i=0}^d a_i\sigma^i(x),\qquad
L_\alpha(x)=\sum_{i=0}^d a_i\alpha^{[i]}\sigma^i(x).
$$

Use the companion matrix $C_L$ of the **original** coefficients: subdiagonal ones, last column $-(a_0,\ldots,a_{d-1})^{\mathsf T}/a_d$, zeros elsewhere. Multiply its entrywise conjugates in order to form $A_L=C_L\sigma(C_L)\cdots\sigma^{n-1}(C_L)$. With $I_d$ the identity on $E^d$ and $\lambda$ viewed in $E$,

$$
\dim_{\mathbb F_q}\ker L_\alpha=\dim_E\ker(A_L-\lambda I_d).
$$

In particular, $\dim_{\mathbb F_q}\ker L=\dim_E\ker(A_L-I_d)$.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [the cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Linear map](../../../modules/linear-map.md), [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) and [eigenspace](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md), [the bracket powers used for projective polynomials](projective-polynomial.md) and [the coefficient twist](coefficient-twist.md)
- [The ordered product of conjugate companion matrices](companion-product.md)

## Proof depends on

- [Companion matrices acting on right remainders](companion-action.md), for the operator with matrix $A_L$, and [right division in the skew-polynomial ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), part 2, for its kernel calculation.
- [The center of the skew-polynomial ring](../../../associative-algebras/embedding-domains-in-skew-fields/skew-polynomial-arithmetic-and-fractions/center-of-the-skew-polynomial-ring.md), for commutation with the formal polynomial $x^{\sigma^n}-\lambda x$ under composition.
- [Greatest common right divisor](../../../associative-algebras/embedding-domains-in-skew-fields/skew-polynomial-arithmetic-and-fractions/right-gcd-bezout.md) and [least common left multiple and degree formula](../../../associative-algebras/embedding-domains-in-skew-fields/skew-polynomial-arithmetic-and-fractions/left-lcm.md), with [degree additivity for skew polynomials](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md).
- The comparison of degrees under twisting in the proof of Proposition 3, p. 10, used in the last step of Theorem 5, p. 12.

## Expansion

Separate the two dimension calculations in Theorem 5. For the matrix kernel, take the greatest common right component $D$ of $L$ and $x^{\sigma^n}-\lambda x$. The proof uses the least common left multiple of the two remaining factors to compute the dimension as the $\sigma$-degree of $D$. For the kernel on $E$, the comparison in Proposition 3 uses $L_\alpha$ and $x^{\sigma^n}-x$. Keep the degree comparison separate from the count of lines in a norm fiber.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–5, including Remark 1 and Proposition 1(i)–(iv); §§2.2–2.4, pp. 6–9, including equation (2) and Proposition 2; §3.1, proof of Proposition 3, p. 10; §3.2, Theorem 5 and proof, pp. 11–12.
- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (2019), §2, Remark 2.3 and Definition 2.6, p. 4, and Theorem 2.8(b)–(d), p. 5, for the skew-polynomial inputs.
