# Fractions with poles in one orbit and coefficient sum zero form a shift difference

Let $L$ be a field, let $\beta\in L$ and $j\ge1$, and let $c_0,c_1,\ldots,c_N\in L$ with $c_0+c_1+\cdots+c_N=0$. Then

$$
\sum_{\ell=0}^N\frac{c_\ell}{(x-\beta-\ell)^j}=G(x+1)-G(x)\qquad\text{with}\qquad
G(x)=-\sum_{i=1}^N\Bigl(\sum_{\ell=i}^Nc_\ell\Bigr)\frac1{(x-\beta-i)^j}\in L(x).
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for the substitution $x\mapsto x+1$

## Proof depends on

None. The sum telescopes.

## Expansion

Compare the formula with Lemma 2.4 of the article cited below, where a zero sum lets one remove the terms at the ends one after the other.

## Sources

- Shaoshi Chen and Michael F. Singer, [*Residues and telescopers for bivariate rational functions*](https://doi.org/10.1016/j.aam.2012.04.003), *Advances in Applied Mathematics* 49, no. 2 (2012), 111–133; in [arXiv:1203.4200v1](https://arxiv.org/pdf/1203.4200v1), Lemma 2.4, pp. 6–7: background, for one orbit at one order.
- The formula for $G$ and its proof are derived here.
