# Monic factors of a Weierstrass polynomial are Weierstrass polynomials

Let $A=\mathcal O_{\mathbb C^{n-1},0}$ be the ring of holomorphic germs in the parameter $z'$. Suppose a Weierstrass polynomial $P\in A[w]$ of positive degree $d$ is written as a product $P=P_1\cdots P_s$ of monic polynomials of positive degrees $d_1,\ldots,d_s$. Then every $P_j$ is a Weierstrass polynomial: on evaluating its coefficient germs at the origin one obtains

$$P_j(0,w)=w^{d_j}.$$

Thus all coefficients below the leading one vanish at the parameter origin. This is a statement about a given polynomial factorization, not about irreducibility of the factors as holomorphic germs in $(z',w)$.

## Depends on

- [Holomorphic Germs](../rings-of-convergent-power-series/holomorphic-germs.md): the coefficient ring consists of germs at the parameter origin.
- [Is Weierstrass Polynomial](is-weierstrass-polynomial.md): the polynomial is monic and all coefficients of lower degree vanish at the origin.
- [Eval At Zero](../rings-of-convergent-power-series/eval-at-zero.md): the variable $w$ stays indeterminate when the coefficient germs are evaluated at zero.

## Proof depends on

- [Map eval At Zero](../rings-of-convergent-power-series/map-eval-at-zero.md): the specialization of $P$ is $w^d$. Each $P_j(0,w)$ remains monic of degree $d_j$ because its leading coefficient is $1$.
- [Eventually spec At mul](../analytic-nullstellensatz/eventually-spec-at-mul.md): specializing the product at the origin gives $\prod_j P_j(0,w)=w^d$.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): let $e_j$ be the least exponent with a nonzero coefficient in $P_j(0,w)$. The lowest coefficient of the product is the product of these nonzero complex coefficients, so its least exponent is $\sum_j e_j$. Its highest exponent is $\sum_j d_j$ since the factors are monic. Both sums equal $d$ for the monomial $w^d$. As $e_j\le d_j$ for each $j$, equality holds for every $j$, leaving only the monic top term in each factor.

## Related topics

- [Irreducible of irreducible poly Embed](../rings-of-convergent-power-series/irreducible-of-irreducible-poly-embed.md): the comparison of irreducibility in the polynomial and germ rings is a different step.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=182), v4.5 (December 9, 2026), §6.4, proof of Theorem 6.4.2, printed p. 182. After making the polynomial factors monic, Lebl specializes their product at the parameter origin to see that the factors are Weierstrass polynomials. Exercise 6.4.7 on the same page concerns the separate irreducibility assertion.
