# Banks-Blundell-Lewbel quadratic Engel curve theorem

Regular integrable demand with budget shares quadratic in log income and linearly independent coefficient vectors cannot have free quadratic coefficients: they must be proportional to price derivatives of one function, which yields the rank-three quadratic almost ideal demand system.

**Setting.** Fix $n\ge3$, prices $p\in\mathbb{R}^n_{++}$ and income $m>0$. Let $a(p)>0$ be homogeneous of degree one, and $b(p)>0$ and $\lambda(p)$ homogeneous of degree zero, all $C^2$. Define $z=\log\bigl(m/a(p)\bigr)$ and the function

$$
\log V(p,m)=\Bigl(\frac{b(p)}{z}+\lambda(p)\Bigr)^{-1}
$$

on the region where $z\ne0$ and the bracket is nonzero.

**Theorem (Banks, Blundell and Lewbel 1997).**

1. The formal Roy shares of $V$, which are the budget shares of a consumer on any regular region where $V$ is an indirect utility, are

$$
w_i=\frac{\partial\log a}{\partial\log p_i}+\frac{\partial\log b}{\partial\log p_i}\,z+\frac{1}{b(p)}\frac{\partial\lambda}{\partial\log p_i}\,z^2 ,
$$

and they satisfy adding-up; the system has rank three when the three coefficient vectors are linearly independent. Arbitrary homogeneous $a,b,\lambda$ need not make $V$ an indirect utility: for $a=p_1^2/p_2$, $b=1$, $\lambda=0$ the formal share of good $2$ is $-1$.
2. Conversely, consider a regular demand system: locally single-valued, with a smooth indirect utility that has positive income derivative and satisfies Roy's identity, and with a symmetric negative semidefinite Slutsky matrix. If its shares have the form $w_i=A_i(p)+B_i(p)\log m+C_i(p)(\log m)^2$ and the coefficient vectors have rank three on the price region under consideration, then, locally, the corresponding indirect utility has the displayed QUAIDS form up to an increasing renumbering of utility. Nonzero quadratic coefficients alone do not exclude the lower-rank case. Utility maximization without regularity is not enough: under a constant utility every demand within the budget is optimal.

## Depends on

- [Gorman's rank-three theorem](gorman-rank-three-theorem.md)
- [Rank of a demand system](demand-system-rank.md)
- [Indirect utility function](../../compensating-variation/indirect-utility.md)

## Proof depends on

- [Roy's identity](../../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Gorman's rank-three theorem](gorman-rank-three-theorem.md)

## Expansion

- Part 1: differentiate $\log V$ in $\log p_i$ and $\log m$ and apply Roy's identity in share form, $w_i=-(\partial\log V/\partial\log p_i)/(\partial\log V/\partial\log m)$.
- Adding-up follows from Euler identities: the log-price derivatives of log a sum to one and those of log b and lambda sum to zero.
- Part 2: by the rank-three theorem the system lies in the logarithmic-polynomial family; impose Slutsky symmetry on the quadratic term and integrate the resulting partial differential equations for the indirect utility.

## Sources

- [Banks, Blundell and Lewbel (1997), Quadratic Engel curves and consumer demand, Review of Economics and Statistics 79](https://doi.org/10.1162/003465397557015)
