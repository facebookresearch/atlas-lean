# Feasible instances of ORIENTED k-COLORING

Fix a natural number $k$. An instance $(n, A)$ is feasible for ORIENTED $k$-COLORING when there are an oriented graph $T$ on $\{0, \dots, k-1\}$ (no loops, and never arcs in both directions between two vertices) and a map $c$ from $\mathbb{N}$ to $\{0, \dots, k-1\}$ such that every arc $(u, v)$ of $A$ is mapped to an arc $(c(u), c(v))$ of $T$.

## Remarks

For $k = 0$ the codomain of $c$ is empty. Even the graph with no vertices and no arcs is therefore infeasible, since $c(0)$ would have to be a color.
