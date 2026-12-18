# Exp–log conversion of a finite marked subset product

Let $B$ be a finite set of objects, each with positive integer size $s(b)$ and $d$ nonnegative integer marks $\kappa_1(b),\ldots,\kappa_d(b)$, where $d$ is a nonnegative integer. For distinct commuting indeterminates $t,u_1,\ldots,u_d$, set $w_b=t^{s(b)}\prod_{j=1}^d u_j^{\kappa_j(b)}$ and let $H(t,u_1,\ldots,u_d)=\sum_{b\in B}w_b$ be the ordinary marked series. Then in $\mathbb Q[u_1,\ldots,u_d][[t]]$,

$$\prod_{b\in B}(1+w_b)=\exp\!\left(\sum_{r=1}^{\infty}\frac{(-1)^{r-1}}{r}H(t^r,u_1^r,\ldots,u_d^r)\right).$$

Empty products are $1$ and empty sums are $0$. The exponential is formal: the summand indexed by $r$ has no term of $t$-degree less than $r$.

## Depends on

- [Parameters on a combinatorial class](combinatorial-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge University Press, 2009, ISBN 978-0-521-89806-5, Theorem I.1, powerset proof, Eqs. (22)–(23), pp. 28–29; Theorem III.1, pp. 165–166.
