# Origin-started span-restricted query rule

Let $d$ be a positive integer and let $X\subseteq\mathbb R^d$ be a known convex set containing $0$. A deterministic query rule is a family of maps $A_t:(X\times\mathbb R^d)^t\to X$ for integers $t\ge0$, specified independently of the objective. The map $A_0$ takes the empty history and gives the first query; $A_t$ gives the next query after $t$ replies. For a convex objective $f:X\to\mathbb R$, the rule is origin-started and span-restricted on $f$ if its first query is $0$ and the following holds for each integer $t\ge1$: for every history $(x_s,g_s)_{s=1}^t$ in which, for $1\le s\le t$, $x_s$ is the query prescribed by $A_{s-1}$ on the preceding pairs and $g_s$ belongs to the subdifferential $\partial f(x_s)$, the next query $A_t((x_s,g_s)_{s=1}^t)$ is a real linear combination of $g_1,\ldots,g_t$. The maps specify queries, not outputs or stopping decisions.

## Depends on

- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

None.

## Sources

- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, doi:10.1561/2200000050, arXiv:1405.4980v2, Section 3.5, equation (3.15) and the preceding paragraph, p. 280.
