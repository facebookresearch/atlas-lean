# Elementary diagonal of a formal power series

Let $K$ be a field of characteristic zero. In a series $F\in K[[x_1,\ldots,x_m]]$ with $m\ge 2$, choose $1\le i<j\le m$. The elementary diagonal $\Delta_{i,j}F$ keeps the terms in which the exponents of $x_i$ and $x_j$ agree and drops the factor in $x_j$ from each retained monomial. It keeps $x_i$ with the common exponent.

For example, with $x=x_1$, $y=x_2$ and $\mathbf z=(x_3,\ldots,x_m)$, write $F=\sum_{a,b\ge 0} f_{a,b}(\mathbf z)x^a y^b$. Renaming the retained variable $t$ gives

$$
(\Delta_{1,2}F)(t,\mathbf z)=\sum_{n\ge 0} f_{n,n}(\mathbf z)t^n.
$$

When $m=2$ the coefficients $f_{a,b}$ are scalars.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Sources

- J. Bell and D. Smertnig, [*D-finite multivariate series with arithmetic restrictions on their coefficients*](https://doi.org/10.4153/S0008414X22000517), *Canadian Journal of Mathematics* **75** (2023), 1745–1779, §7, primitive diagonal operators immediately before Lemma 7.1.
