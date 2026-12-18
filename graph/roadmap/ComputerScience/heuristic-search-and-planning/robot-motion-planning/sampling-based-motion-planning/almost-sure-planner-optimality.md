# Almost-sure asymptotic optimality of a sampling planner

For an open-goal planning instance $(F,x_0,G)$ and an admissible cost $c$, let $\mathcal G_n$ be the finite graph returned by the planner at iteration $n\ge 1$. The graphs are defined on a common probability space for the sample sequence. Their vertices lie in $F$, and each edge represents a straight-line segment contained in $F$. Consider all finite walks $v_0,\ldots,v_m$ in $\mathcal G_n$ with $v_0=x_0$ and $v_m\in\overline G$, following edge directions when the graph is directed. For $m\ge 1$, the $i$th edge is parametrized by $e_i(t)=(1-t)v_{i-1}+tv_i$ on $[0,1]$, for $1\le i\le m$. Use $e_1$ for the first edge and concatenate each subsequent edge on the right using $\mid$, so the parentheses are fixed. A walk of length zero at $x_0$ represents the constant path there if $x_0$ is a graph vertex in $\overline G$. Let $Y_n$ be the infimum of $c$ over these parametrized paths, with $\inf\varnothing=+\infty$, and assume that these extended costs are measurable. The planner is asymptotically optimal if, for every such instance and admissible cost admitting a robustly optimal solution of finite cost $c^*$, $\mathbb P(\limsup_{n\to\infty}Y_n=c^*)=1$. Every path counted by $Y_n$ is feasible, so $Y_n\ge c^*$ and this condition is equivalent to $Y_n\to c^*$ almost surely.

## Depends on

- [Feasible path to an open goal region](feasible-path-to-open-goal.md)
- [Robustly optimal solution of a path-planning problem](robustly-optimal-path.md)

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, "Sampling-based Algorithms for Optimal Motion Planning", The International Journal of Robotics Research (2011), author manuscript at https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf, Section 2.1, path concatenation; Sections 3.1 and 4, graph and sampling conventions; Section 4.2, Definition 24 and the following observation, manuscript p. 22.
