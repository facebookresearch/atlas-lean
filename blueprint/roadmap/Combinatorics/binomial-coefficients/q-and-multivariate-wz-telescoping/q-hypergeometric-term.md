# Basic (q-) hypergeometric and q-proper terms

A $q$-hypergeometric term is a sequence whose consecutive term ratio is a rational function of $q^k$, and a $q$-proper hypergeometric term factors into a polynomial in $(q^n, q^k)$, finite $q$-Pochhammer ratios, and quadratic powers of $q$.

Let $K$ be a field of characteristic $0$ and let $q$ be an indeterminate over $K$ (or a nonzero element of $K$ that is not a root of unity). A sequence $t : \mathbb{Z}_{\ge k_0} \to K(q)$ is a **$q$-hypergeometric term** if there exist polynomials $p, s \in K(q)[x]$ ($s \neq 0$) and $N_0 \ge k_0$ such that

$$
s(q^k)\, t(k + 1) = p(q^k)\, t(k)
$$

for all $k \ge N_0$ with $s(q^k) \neq 0$.

A bivariate function $F(n, k)$ over $K(q)$ is a **$q$-proper hypergeometric term** if it can be written as

$$
F(n, k) = P(q^n, q^k)\, \frac{\prod_{s=1}^{u} (\alpha_s;\, q)_{a_s n + b_s k + c_s}}{\prod_{s=1}^{v} (\beta_s;\, q)_{u_s n + v_s k + w_s}}\, q^{\lambda n^2 + \mu n k + \nu k^2}\, \xi^k
$$

where $P \in K(q)[X, Y]$, $a_s, b_s, u_s, v_s, c_s, w_s \in \mathbb{Z}$, $2\lambda, \mu, 2\nu \in \mathbb{Z}$, $\xi, \alpha_s, \beta_s \in K(q)^\times$, and the shifted $q$-Pochhammer symbol is $(a; q)_m = \prod_{j=0}^{m-1} (1 - a q^j)$ for $m \ge 0$ (specializing to [Finite $Q$-Pochhammer symbol](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/q-poch-fin.md) at $a = q$), with $1/(q; q)_{-m} = 0$ for $m \ge 1$.

## Remarks

The coefficients of [Basic hypergeometric series](../../../Analysis/special-functions/hypergeometric-functions/basic-hypergeometric-series/basic-hypergeometric-series.md) are the standard examples of $q$-hypergeometric terms.

## Depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)
- [Finite $Q$-Pochhammer symbol](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/q-poch-fin.md)

## Proof depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)
- [Finite $Q$-Pochhammer symbol](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/q-poch-fin.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§5, $q$-proper hypergeometric terms), <https://doi.org/10.1007/BF02100618>.
- T. H. Koornwinder, "On Zeilberger's algorithm and its $q$-analogue," *J. Comput. Appl. Math.* 48 (1993), 91–111 (§2), <https://doi.org/10.1016/0377-0427(93)90317-5>.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press (2004), Chapter 1 (§1.2), <https://doi.org/10.1017/CBO9780511526254>.
