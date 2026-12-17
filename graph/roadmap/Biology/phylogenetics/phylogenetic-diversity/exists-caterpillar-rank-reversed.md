# On a caterpillar, the extinction of the taxon with the lowest index can reverse the ranking

Let $n \ge 2$ and let $T$ be the caterpillar with $n$ leaves (`Digraph.caterpillar`), on the
vertices $0, \dots, 2n - 2$ with root $0$: an edge from $u$ to $u + 1$ for $u < n - 2$, an edge from
$u$ to the leaf $n - 1 + u$ for $u \le n - 2$, and an edge from $n - 2$ to the leaf $2n - 2$. Let
its leaves be labelled bijectively by a finite set $X$. Then there are lengths $\lambda_e > 0$ on
the edges $e$ of $T$ and a taxon $x_0 \in X$ such that $FP_T$ is injective on $X$, $FP_T(x_0) \le
FP_T(x)$ for every $x \in X$, and, for $\tilde X = X \setminus \{x_0\}$ and all $x, y \in \tilde X$,
$FP_T(x) < FP_T(y)$ if and only if $FP_{\tilde T}(y) < FP_{\tilde T}(x)$. Here $FP_T(x) = \sum_e
\lambda_e / D_e$, summed over the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a
descendant of $w$, where $D_e$ is the number of taxa whose leaves are $w$ or descendants of $w$, and
$FP_{\tilde T}(x)$ is the same sum with $D_e$ replaced by the number of such taxa in $\tilde X$.

## Sources

- Fischer, Francis and Wicke (2023), Corollary 1 (p. 6 of arXiv:2107.00748v1), derived there from their Theorem 2, with $FP_{\tilde T}$ the Fair Proportion index of the subtree induced by $\tilde X$; the explicit edge lengths and the direct proof are given here.
