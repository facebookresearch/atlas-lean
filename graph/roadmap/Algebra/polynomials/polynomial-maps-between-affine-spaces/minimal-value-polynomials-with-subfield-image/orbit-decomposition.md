# Orbit decomposition for minimal value-set polynomials with subfield image

Let $q$ be a prime power, $n\ge 1$, $K=\mathbb F_q$, and $E=\mathbb F_{q^n}$, with $K$ identified with its subfield in $E$. For a nonconstant $F\in E[X]$, write $V_F=\{F(t):t\in E\}$. Its value set is **minimal** if

$$
|V_F|=\left\lfloor\frac{q^n-1}{\deg F}\right\rfloor+1.
$$

Let $W$ consist of the constant polynomials in $K$ and the nonconstant polynomials in $E[X]$ with minimal value set and $V_F=K$. Equivalently, $W$ is the set of polynomial solutions of

$$
F^q-F=(X^{q^n}-X)F',
$$

where $F'$ is the formal derivative. This description includes $q=2$; the equality is in $E[X]$, not just an equality of functions on $E$.

For a word $(a_0,\ldots,a_{n-1})\in\{0,1\}^n$, use the exponent $k=\sum_{j=0}^{n-1}a_jq^j$. Rotate words by $(a_0,\ldots,a_{n-1})\mapsto(a_{n-1},a_0,\ldots,a_{n-2})$. Choose one exponent $k$ from each rotation orbit, and let $d_k$ be the length of that orbit. With $\operatorname{rem}(H)$ denoting the polynomial remainder of $H$ on division by $X^{q^n}-X$, set

$$
V_k=\left\{\sum_{j=0}^{d_k-1}\operatorname{rem}\!\left((\alpha X^k)^{q^j}\right):\alpha\in\mathbb F_{q^{d_k}}\right\}\subseteq E[X].
$$

Here $d_k\mid n$, so the coefficient $\alpha$ ranges over a subfield of $E$. Each $V_k$ is a $K$-vector subspace of $W$, and the sum over the chosen representatives is an internal direct sum:

$$
W=\bigoplus_k V_k,\qquad \dim_K V_k=d_k,\qquad \dim_K W=2^n.
$$

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) supplies fields of the given sizes; the [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §4, describes the Frobenius generator for a finite-field extension.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient ring construction here with coefficients in $E$, and [Evaluation of a regular function at a point](../aeval.md) specializes to the evaluation used in $V_F$.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) gives the orbits for cyclic rotation; [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) supplies the setting over $K$, with dimension measured by the size of a basis.
- The derivative is the standard formal derivative, sending $cX^i$ to $icX^{i-1}$ for $i>0$ and constants to zero. [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md) gives $\operatorname{rem}$: each orbit term uses the unique remainder of degree less than $q^n$ modulo the monic polynomial $X^{q^n}-X$.

## Proof depends on

- Lemma 4.1 (v1, pp. 9–10) identifies the differential identity with minimality and image $K$ for nonconstant polynomials taking values in $K$, including the binary field case.
- Theorem 4.7 (v1, pp. 12–13) characterizes the members of $W$ as sums of Frobenius orbit sums with base-$q$ exponent digits in $\{0,1\}$, the input for the decomposition in §4.1.

## Expansion

Formalize Theorem 4.8 with the polynomial orbit sums indexed by one representative per rotation orbit and all dimensions taken over $K$.

## Sources

- Herivelto Borges and Ricardo Conceição, [*On the characterization of minimal value set polynomials*](https://doi.org/10.1016/j.jnt.2012.08.030), *Journal of Number Theory* **133** (2013), no. 6, 2021–2035. Locators for [arXiv:1108.1852v1](https://arxiv.org/pdf/1108.1852v1): value-set bound (1), p. 1; equation (13) and Lemma 4.1, pp. 9–10; Theorem 4.7 and (19), pp. 12–13; orbit spaces and Theorem 4.8, pp. 13–14.
