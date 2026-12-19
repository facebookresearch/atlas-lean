# The weighted Edmonds matrix of Mulmuley, Vazirani and Vazirani

Let $G$ be a bipartite graph whose left and right vertex sets are both indexed by $\{1, \dots, n\}$ (the case $n = 0$ included), and let $w$ assign a natural number $w(i, j) \ge 0$ to each edge $ij$ of $G$, joining left vertex $i$ to right vertex $j$. The **weighted Edmonds matrix** of $G$ and $w$ is the $n \times n$ integer matrix $B$ with

$$B_{ij} = \begin{cases} 2^{w(i, j)} & \text{if } ij \text{ is an edge of } G, \\ 0 & \text{otherwise.} \end{cases}$$

In particular an edge of weight $0$ gives the entry $1$, not $0$.

## Remarks

The source's claims beyond the statement above. The weight of a perfect matching $M$ of $G$ is $w(M) = \sum_{e \in M} w(e)$, and $w$ is **isolating** if exactly one perfect matching attains the minimum weight (Mulmuley, Vazirani and Vazirani, 1987, §3 and §4 (not read; unverified)). [Is Isolating Edmonds Weight iff](is-isolating-edmonds-weight-iff.md) states an equivalent form of the condition.

## Sources

- K. Mulmuley, U. V. Vazirani and V. V. Vazirani, "Matching is as Easy as Matrix Inversion", Combinatorica 7(1), 1987.
- R. Motwani and P. Raghavan, "Randomized Algorithms", Cambridge University Press, 1995.
