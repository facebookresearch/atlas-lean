# Factorial degrees and multipliers modulo ninety

For an integer $d\ge 2$, let $s(d)$ be the least nonnegative integer $k$ such that $d\mid k!$. For each nonnegative integer $r$, put $g_r=\gcd(90,r!)$, with $0!=1$. Write $\beta_1>\cdots>\beta_t$ for the distinct values of $s(g_r)$ over the indices with $g_r>1$. For each $j\in\{1,\ldots,t\}$, define the multiplier $\alpha_j=90/g_{\beta_j}$. Then the ordered list of pairs is

$$((\beta_j,\alpha_j))_{j=1}^{t}=((6,1),(5,3),(3,15),(2,45)).$$

## Proof

The factorial gcds at $r=0$ and $r=1$ are both $1$, so those indices contribute no degree. Since $90\mid 6!$, the gcd is $90$ at every index $r\ge 6$. The factorial-degree calculation therefore reduces to the following table.

| $r$ | $2$ | $3$ | $4$ | $5$ | $6$ |
| --- | --- | --- | --- | --- | --- |
| $g_r$ | $2$ | $6$ | $6$ | $30$ | $90$ |
| $s(g_r)$ | $2$ | $3$ | $3$ | $5$ | $6$ |

The repeated value $3$ contributes only one degree. Reading the distinct degrees in decreasing order and evaluating $90/g_{\beta_j}$ at each gives the four pairs.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)

## Proof depends on

- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, equation (2), p. 3, for $s$; §2.2, equations (4)–(5) and Example 6, pp. 7–8, for the factorial gcd table and the ordered pairs.
