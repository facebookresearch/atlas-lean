# The lexicographic path ordering is total on ground terms

Let $\succ_{\mathrm{lpo}}$ be the [lexicographic path ordering](lexicographic-path-ordering.md) induced by a precedence $\succ$ that is total on the function symbols $\Omega$ of $\Sigma$. Then $\succ_{\mathrm{lpo}}$ is total on ground terms: for all $s, t \in T_\Sigma(\emptyset)$, $s \succ_{\mathrm{lpo}} t$ or $t \succ_{\mathrm{lpo}} s$ or $s = t$.

## Proof sketch

Proceed by strong induction on the total number of nodes $|s|+|t|$. Ground terms contain no variables, so $s = f(s_1, \dots, s_m)$ and $t = g(t_1, \dots, t_n)$ with $m, n \ge 0$, and clause 1 never applies.

- If $s_i \succeq_{\mathrm{lpo}} t$ for some $i$, then $s \succ_{\mathrm{lpo}} t$ by clause 2(a). Symmetrically, if $t_j \succeq_{\mathrm{lpo}} s$ for some $j$, then $t \succ_{\mathrm{lpo}} s$.
- Otherwise, for each $i$, $s_i \ne t$ and not $s_i \succ_{\mathrm{lpo}} t$, so the induction hypothesis for the pair $(s_i, t)$ gives $t \succ_{\mathrm{lpo}} s_i$. Symmetrically, $s \succ_{\mathrm{lpo}} t_j$ for every $j$. Because $\succ$ is total, $f \succ g$, $g \succ f$ or $f = g$. If $f \succ g$, then $s \succ_{\mathrm{lpo}} t$ by clause 2(b); if $g \succ f$, then $t \succ_{\mathrm{lpo}} s$ by clause 2(b).
- If $f = g$, then $m = n$. If $s_i = t_i$ for all $i$, then $s = t$. Otherwise let $k$ be the first index with $s_k \ne t_k$. The induction hypothesis gives $s_k \succ_{\mathrm{lpo}} t_k$ or $t_k \succ_{\mathrm{lpo}} s_k$, so the argument lists are lexicographically ordered one way or the other, and clause 2(c) gives $s \succ_{\mathrm{lpo}} t$ or $t \succ_{\mathrm{lpo}} s$.

## Remarks

Distinct variables $x,y$ need not be comparable because neither occurs in the other. Distinct ground constants with incomparable root symbols need not be comparable either. These cases explain the two restrictions in the statement.

## Depends on

- [Lexicographic path ordering](lexicographic-path-ordering.md)

## Proof depends on

- [Well-founded induction, here on the sum of the two term sizes](../../../Order/ordered-sets/well-founded-induction.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.5, Theorem 4.30, p. 120, and the induction on the sum of term sizes. The claim is comparability on ground terms, not on arbitrary open terms.
