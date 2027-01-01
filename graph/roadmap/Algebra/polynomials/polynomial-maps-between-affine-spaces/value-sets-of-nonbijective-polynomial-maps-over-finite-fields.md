# Value sets of nonbijective polynomial maps over finite fields

Let $q$ be a prime power and $n\ge 1$. Take $n$ polynomials in $X_1,\ldots,X_n$ over $\mathbb F_q$, and let $F:\mathbb F_q^n\to\mathbb F_q^n$ be the map obtained by evaluating all of them at the same point. Assume that $F$ is nonconstant and not bijective.

Reduce each coordinate polynomial modulo $(X_1^q-X_1,\ldots,X_n^q-X_n)$ so that its degree in each variable is at most $q-1$. These representatives give the same map on $\mathbb F_q^n$. Let $d$ be the largest **total degree** of their monomials with nonzero coefficient, taken over all coordinates. Thus $1\le d\le n(q-1)$.

The value set $V_F=\{F(a):a\in\mathbb F_q^n\}$ is the image of the whole map. The number of distinct output vectors satisfies

$$
|V_F|\le q^n-\min\!\left\{\frac{n(q-1)}{d},\ q\right\}.
$$

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md), for the coefficient field of prime-power size $q$.
- [Regular functions](regular-function.md) and [Evaluation of a regular function at a point](aeval.md), for the distinction between the polynomial vector and the map whose image is counted.
- [Pow mul card sub one add one](../../../FieldTheory/finite-fields/pow-card-sub-one/pow-mul-card-sub-one-add-one.md), with multiplier $1$, for $a^q=a$ at every field element, including zero. This is the relation used in the coordinate reduction.

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §§1 and 4, for extension degree and finite fields, and [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for coordinates in a basis. Mullen–Wan–Wang use an $\mathbb F_q$-basis of $\mathbb F_{q^n}$ to encode both the input and the output without changing the number of values (arXiv v1, p. 4).
- Lemma 2.2 (v1, pp. 3–4) bounds the image deficit below by $U(g)$ for the encoded univariate map $g$. Equation (4) defines this integer by power sums of lifts. Lemma 2.3 (pp. 4–5) bounds it using the degrees of the original multivariate coordinates, not the univariate degree of $g$.
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the divisibility at the characteristic prime used in the lifted power-sum estimate (v1, p. 5).
- [Lifting a finite field grid for low-degree power sums](lifting-a-finite-field-grid-for-power-sums.md)
- [Missing values from congruent lifted power sums](missing-values-from-congruent-lifted-power-sums.md)
- A finite extension of degree $n$ of $\mathbb F_q$ has $q^n$ elements, and coordinates in any basis identify it bijectively with $\mathbb F_q^n$.

## Expansion

Check the reduction and total-degree conventions against the source. For a direct comparison, encode the output by an extension-field basis and use the identity map as the comparison list. Apply the lifted grid estimate to both lists through the largest integer strictly below both $n(q-1)/d$ and $q$. Reduce the two monic products before counting the missing factors.

## Related results

- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md) concerns the univariate case. For $n=1$, (2) gives Wan's earlier bound, recalled in Mullen–Wan–Wang, v1, pp. 1–2, (3).

## Sources

- Gary L. Mullen, Daqing Wan and Qiang Wang, [*Value sets of polynomial maps over finite fields*](https://doi.org/10.1093/qmath/has026), *The Quarterly Journal of Mathematics* **64** (2013), no. 4, 1191–1196. Locators refer to [arXiv:1210.8119v1](https://arxiv.org/pdf/1210.8119v1): §2, p. 2, polynomial vector (1), reduction and degree conventions, and Theorem 2.1, (2); Lemmas 2.2–2.3 and proof, pp. 3–5.
