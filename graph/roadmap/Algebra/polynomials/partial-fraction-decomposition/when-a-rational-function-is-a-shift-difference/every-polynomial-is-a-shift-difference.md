# Every polynomial is a shift difference of a polynomial in characteristic zero

Let $K$ be a field of characteristic zero and let $p\in K[x]$. Then there is $q\in K[x]$ with

$$
p(x)=q(x+1)-q(x),
$$

and $q$ is unique up to an additive constant. If $p\ne0$, then $\deg q=\deg p+1$ for every such $q$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), here over $K$

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for the map $q\mapsto q(x+1)-q(x)$ on polynomials of bounded degree

## Expansion

Compare the statement with the treatment of the polynomial part in the proof of Proposition 2.5 of the article cited below.

## Sources

- Shaoshi Chen and Michael F. Singer, [*Residues and telescopers for bivariate rational functions*](https://doi.org/10.1016/j.aam.2012.04.003), *Advances in Applied Mathematics* 49, no. 2 (2012), 111–133; in [arXiv:1203.4200v1](https://arxiv.org/pdf/1203.4200v1), proof of Proposition 2.5, pp. 6–7: background, for the polynomial part.
- The proof is derived here.
