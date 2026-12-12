# Every positive vector is a vector of Fair Proportion indices

Let $T$ be a finite rooted
tree with root $\rho$, given as a digraph with edges directed away from the root: $\rho$ has no
parent, every other vertex has exactly one parent, and every vertex is reachable from $\rho$.
Suppose that $\rho$ is not a leaf, and that the leaves (the vertices without children) are
labelled bijectively by a finite set $X$. Then for every $\theta \colon X \to \mathbb{R}$ with
$\theta_x > 0$ for all $x \in X$ there are lengths $\lambda_e > 0$ on the edges $e$ of $T$ with
$FP_T(x) = \theta_x$ for every $x \in X$, where $FP_T(x) = \sum_e \lambda_e / D_e$, summed over
the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a descendant of $w$, and $D_e$ is the
number of taxa whose leaves are $w$ or descendants of $w$.

## Sources

- Fischer, Francis and Wicke (2023), Lemma 7 (p. 30 of arXiv:2107.00748v1), for rooted binary phylogenetic trees, where it is credited to the proof of Theorem 2 of Wicke, Mooers and Steel (2021); the statement for rooted trees whose root is not a leaf is proved here.
