# Best-cost convergence for nested roadmaps

Let $(G_n)_{n\ge 1}$ be a sequence of finite graphs with $G_n$ a subgraph of $G_{n+1}$ for every $n$. Fix a start vertex and a set of goal vertices in the ambient vertex set. A solution in $G_n$ is a graph path from the start to a goal vertex. Assign each solution path a nonnegative cost that is independent of the index of the graph containing it, and assume the minimum is attained whenever a graph contains a solution. Let $Y_n$ be that minimum in $G_n$, or $+\infty$ if $G_n$ contains no solution. Then $Y_{n+1}\le Y_n$ for every $n$, and $Y_n$ converges to $\inf_{n\ge 1}Y_n$ in the extended nonnegative reals.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, Sampling-based Algorithms for Optimal Motion Planning, The International Journal of Robotics Research (2011), Sec. 4.2, Lemma 26, manuscript p. 23, https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf.
