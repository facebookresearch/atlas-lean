# Shapley–Folkman lemma

Let $n \ge 1$ and $m \ge 1$, and let $S_1, \dots, S_m$ be nonempty compact subsets of $\mathbb{R}^n$. Write $S_1 + \dots + S_m = \{s_1 + \dots + s_m : s_i \in S_i \text{ for every } i\}$ for their Minkowski sum and $\operatorname{conv}$ for the convex hull, and let

$$
x \in \operatorname{conv}(S_1 + \dots + S_m).
$$

Then there are points $y_i \in \operatorname{conv} S_i$ for $i = 1, \dots, m$ with $y_1 + \dots + y_m = x$ and $y_i \in S_i$ for all but at most $n$ indices $i$.

## Remarks

The number of exceptional indices is bounded by the dimension $n$, independently of the number $m$ of summands. The source states the lemma for $m > n$; when $m \le n$ any decomposition of $x$ from the identity $\operatorname{conv}(S_1 + \dots + S_m) = \operatorname{conv} S_1 + \dots + \operatorname{conv} S_m$ has at most $m \le n$ exceptions.

## Proof sketch

1. *Representation.* Since $\operatorname{conv}(S_1 + \dots + S_m) = \operatorname{conv} S_1 + \dots + \operatorname{conv} S_m$, write $x = \sum_i x_i$ with $x_i \in \operatorname{conv} S_i$, and by Carathéodory's theorem write each $x_i = \sum_j \lambda_{ij} s_{ij}$ as a convex combination of finitely many points $s_{ij} \in S_i$.
2. *Vertex.* The weights $(\lambda_{ij})$ form a point of the polytope of nonnegative weights satisfying the $n$ linear equations $\sum_{i,j} \lambda_{ij} s_{ij} = x$ and the $m$ equations $\sum_j \lambda_{ij} = 1$. This polytope is nonempty and bounded, so it has a vertex, and at a vertex at most $n + m$ weights are positive.
3. *Counting.* Each index $i$ has at least one positive weight, so at most $n$ indices have two or more positive weights. For every other index, $y_i = s_{ij}$ for the single $j$ with $\lambda_{ij} = 1$ lies in $S_i$; for the exceptional indices take $y_i = \sum_j \lambda_{ij} s_{ij} \in \operatorname{conv} S_i$.

## Proof depends on

- [Carathéodory's convexity theorem](convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)

## Sources

- Ross M. Starr, "Quasi-Equilibria in Markets with Non-Convex Preferences", *Econometrica* 37(1):25–38, 1969, [doi:10.2307/1909201](https://doi.org/10.2307/1909201), Appendix 2: Lemma 2 and its Corollary, which Starr reproduces from Shapley and Folkman.
