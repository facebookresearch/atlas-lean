# Descending a sparse quotient through a power substitution

Fix positive integers $n$ and $B$ and let $g\in\mathbb C[x]$. Suppose there exist $p,q\in\mathbb C[x]$ with $q\ne0$, each having at most $B$ nonzero coefficients, such that

$$
g(x^n)=\frac{p(x)}{q(x)}\quad\text{in }\mathbb C(x).
$$

Then there are $u,v\in\mathbb C[x]$ with $v\ne0$, each having at most $B$ nonzero coefficients, such that $g(x)=u(x)/v(x)$. Neither representation is required to be in lowest terms. The counts include nonzero constant coefficients and give zero for the zero polynomial.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every element of the fraction field is a quotient of embedded elements](../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)
- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md), for substitution of $x^n$ for $x$.

## Proof depends on

- Each polynomial has a unique expression $\sum_{r=0}^{n-1}x^r p_r(x^n)$ by residue classes of its exponents. Each $p_r$ has at most as many terms as the original polynomial.
- Multiplication by $g(x^n)$ preserves the residue classes, and substitution of $x^n$ is injective for $n>0$.

## Sources

- Clemens Fuchs, Vincenzo Mantova and Umberto Zannier, [*On fewnomials, integral points and a toric version of Bertini's theorem*](https://arxiv.org/pdf/1412.4548v3), arXiv:1412.4548v3 (10 January 2017), §2.1, warning on p. 8, and §2.3, Lemma 2.8 and its proof, p. 11. The [arXiv listing](https://arxiv.org/abs/1412.4548v3) gives the journal reference, *J. Amer. Math. Soc.* **31** (2018), 107–134.
- Mathlib, [`Polynomial.coeff_contract`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L186-L195 "Polynomial.coeff_contract") and [`Polynomial.contract_mul_expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L214-L229 "Polynomial.contract_mul_expand"), for extracting the coefficients at multiples of $n$ and commuting this extraction with multiplication by $g(x^n)$, respectively. These identities concern the residue class zero.
