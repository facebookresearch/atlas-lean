# Rank-reversing extinctions take a taxon from every cherry

Let $T$ be a finite rooted
tree with root $\rho$, given as a digraph with edges directed away from the root: $\rho$ has no
parent, every other vertex has exactly one parent, and every vertex is reachable from $\rho$.
Its leaves (the vertices without children) are labelled bijectively by a finite set $X$, and
every edge $e$ has a real length $\lambda_e$. For $x \in X$ let $FP_T(x) = \sum_e \lambda_e /
D_e$, summed over the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a descendant of
$w$, where $D_e$ is the number of taxa whose leaves are $w$ or descendants of $w$. Let $X'
\subseteq X$, let $\tilde X = X \setminus X'$, and for $x \in \tilde X$ let $FP_{\tilde T}(x)$
be the same sum with $D_e$ replaced by the number of taxa of $\tilde X$ whose leaves are $w$ or
descendants of $w$. Suppose that $FP_T$ is injective on $X$, and that for all $x, y \in \tilde
X$, $FP_T(x) < FP_T(y)$ if and only if $FP_{\tilde T}(y) < FP_{\tilde T}(x)$. Then for any two
distinct taxa $a$ and $b$ whose leaves have the same parent (a cherry), $a \in X'$ or
$b \in X'$.

## Sources

- Fischer, Francis and Wicke (2023), Theorem 1 (p. 5 of arXiv:2107.00748v1), for rooted binary phylogenetic trees with $|X| \ge 3$ and strictly positive edge lengths, with $FP_{\tilde T}$ the Fair Proportion index of the subtree induced by $\tilde X$; the statement for all rooted trees, real edge lengths and sizes of $X$, with $FP_{\tilde T}$ as above, is proved here.
