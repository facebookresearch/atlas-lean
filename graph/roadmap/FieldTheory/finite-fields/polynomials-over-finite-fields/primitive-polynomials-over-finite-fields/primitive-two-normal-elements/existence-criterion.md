# Existence criterion for a primitive 2-normal element

Let $q$ be a prime power and $n\ge1$ an integer. Write $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$. An element $\alpha\in E^\times$ is **primitive** if its multiplicative order is $q^n-1$.

To test **2-normality over $K$**, form the polynomial

$$
g_\alpha(X)=\sum_{i=0}^{n-1}\alpha^{q^i}X^{n-1-i}\in E[X].
$$

The condition is that the monic **polynomial gcd** of $X^n-1$ and $g_\alpha(X)$ in $E[X]$ has degree exactly two. Equivalently, the subspace of $E$ spanned over $K$ by $\{\alpha^{q^i}:0\le i<n\}$ has codimension two.

There exists an $\alpha\in E^\times$ that is both primitive and 2-normal over $K$ if and only if one of these alternatives holds:

- $n\ge5$ and $\gcd(q^3-q,n)>1$, where this is the **integer gcd** of $q^3-q$ and $n$;
- $n=4$ and $q\equiv1\pmod 4$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies finite fields of prime-power order; the [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §4, describes the $q$-power Frobenius over $\mathbb F_q$.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) gives the order of $\alpha$ in the multiplicative group, and [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) supplies the vector-space setting for the span of its conjugates.
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomial ring, taken here over $E$; Definition 1.1 and Theorem 2.6 of Aguirre–Neumann (v2, pp. 2, 4) relate the degree of the polynomial gcd to the codimension of the span.
- [Degree gives Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md) makes $E[X]$ a Euclidean domain, and [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md) gives the gcd; its degree does not depend on the unit normalization.

## Proof depends on

- For $n\ge5$, Lemma 3.2 (v2, p. 8) gives the arithmetic obstruction to 2-normality, while the estimates for characters and the sieve in §3 provide sufficient conditions for primitivity and 2-normality together.
- Sections 4–5 (v2, pp. 13–22) use those bounds and finite checks to cover the admissible extensions of degree at least five.
- Section 6 (v2, pp. 22–26) handles degree four separately, with the congruence criterion in Theorem 6.4.

## Expansion

Formalize Theorem 1.2 using the polynomial criterion for 2-normality and the multiplicative order of the same field element.

## Sources

- Josimar J. R. Aguirre and Victor G. L. Neumann, [*Existence of primitive 2-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2021.101864), *Finite Fields and Their Applications* **73** (2021), article 101864. Locators for [arXiv:2007.11169v2](https://arxiv.org/pdf/2007.11169v2): primitivity p. 1; Definition 1.1 p. 2; Theorem 1.2 p. 3; Theorem 2.6 p. 4; proofs in §§3–6. The authors credit Huczynska, Mullen, Panario and Thomson for the definition of $k$-normality and the equivalent Frobenius-span criterion. The earlier Reis–Thomson theorem treats codimension one, not codimension two.
