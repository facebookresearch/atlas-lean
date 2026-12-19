# Banks-Blundell-Lewbel quadratic Engel curve theorem

Integrable demand with budget shares quadratic in log income cannot have free quadratic coefficients: they must be proportional to price derivatives of one function, which yields the rank-three quadratic almost ideal demand system.

**Setting.** Fix $n\ge3$, prices $p\in\mathbb{R}^n_{++}$ and income $m>0$. Let $a(p)>0$ be homogeneous of degree one, and $b(p)>0$ and $\lambda(p)$ homogeneous of degree zero, all $C^2$. Define $z=\log\bigl(m/a(p)\bigr)$ and the indirect utility

$$
\log V(p,m)=\Bigl(\frac{b(p)}{z}+\lambda(p)\Bigr)^{-1}
$$

on the region where $z\ne0$ and the bracket is nonzero.

**Theorem (Banks, Blundell and Lewbel 1997).**

1. By Roy's identity the budget shares of $V$ are

$$
w_i=\frac{\partial\log a}{\partial\log p_i}+\frac{\partial\log b}{\partial\log p_i}\,z+\frac{1}{b(p)}\frac{\partial\lambda}{\partial\log p_i}\,z^2 ,
$$

and they satisfy adding-up; the system has rank three when the three coefficient vectors are linearly independent.
2. Conversely, if utility-generated shares have the form $w_i=A_i(p)+B_i(p)\log m+C_i(p)(\log m)^2$ and the coefficient vectors have rank three on the price region under consideration, then the corresponding indirect utility has the displayed QUAIDS form up to monotone transformation. Nonzero quadratic coefficients alone do not exclude the lower-rank case.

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
