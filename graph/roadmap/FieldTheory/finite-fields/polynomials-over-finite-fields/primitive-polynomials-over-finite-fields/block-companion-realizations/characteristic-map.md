# Realizing a prescribed irreducible or primitive characteristic polynomial

Let $q$ be a prime power and $m,n\ge1$ integers. An $(m,n)$-block companion matrix is an $mn\times mn$ matrix over $\mathbb F_q$ with $n$ rows and $n$ columns of $m\times m$ blocks. The block in row $i+1$ of the last column is $C_i$ for $0\le i<n$; these blocks can be chosen independently. In every other block column the only nonzero block is the identity $I_m$ immediately below the diagonal. Thus the layout is

$$T=\begin{pmatrix}0&0&\cdots&0&C_0\\ I_m&0&\cdots&0&C_1\\ 0&I_m&\ddots&\vdots&C_2\\ \vdots&&\ddots&0&\vdots\\ 0&\cdots&0&I_m&C_{n-1}\end{pmatrix},$$

with $T=C_0$ when $n=1$. Write $\chi_T(X)=\det(XI_{mn}-T)$.

Every monic irreducible polynomial $f\in\mathbb F_q[X]$ of degree $mn$ equals $\chi_T$ for at least one such $T$. In particular, every primitive polynomial of this degree equals $\chi_T$ for a block companion **Singer cycle**: an invertible $T$ of multiplicative order $q^{mn}-1$. A primitive polynomial here is the minimal polynomial over $\mathbb F_q$ of a generator of $\mathbb F_{q^{mn}}^\times$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Primitive polynomial over a finite field](../is-primitive-polynomial.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for the characteristic polynomial as a formal determinant.
- [Order of the general linear group over a finite field](../../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md), for the group of invertible matrices.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Tower law for degrees of field extensions](../../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for the degree of a root over the intermediate field.
- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §§1 and 4, for minimal polynomials in a simple extension and the subfield $\mathbb F_{q^m}\subseteq\mathbb F_{q^{mn}}$.
- In the proof of Proposition 2.2, take a root $\alpha$ of $f$ and form the scalar companion matrix for its degree-$n$ minimal polynomial over $\mathbb F_{q^m}$. Replace a coefficient from that field by the $m\times m$ matrix for multiplication by it in a fixed $\mathbb F_q$-basis. This substitution respects sums and products (v1, (4), p. 3).
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for annihilation by the characteristic polynomial. The constructed block matrix is annihilated by $f$; its minimal polynomial must be the irreducible $f$, already of full degree $mn$ (v1, pp. 3–4).
- Ghorpade–Ram recall from Ghorpade–Hasan–Kumari, Proposition 3.1, that an invertible matrix is a Singer cycle exactly when its characteristic polynomial is primitive (v1, §2, p. 3).

## Expansion

Formalize the characteristic-map surjectivity in Ghorpade–Ram, Proposition 2.2 (v1, pp. 3–4), with block orientation as in (1).

## Related results

- [Order of the root of a primitive polynomial](../root-order-of.md)

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. Locators in the authors’ [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1): block form (1), p. 1; the characteristic maps and Proposition 2.2, pp. 3–4. The primitive-only surjectivity of Ghorpade–Hasan–Kumari, Theorem 6.1, is recalled as Proposition 2.1 on p. 3.
