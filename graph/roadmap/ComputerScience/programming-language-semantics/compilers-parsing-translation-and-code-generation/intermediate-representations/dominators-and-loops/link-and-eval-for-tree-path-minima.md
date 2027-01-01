# LINK and EVAL for tree-path minima

Fix a finite rooted tree $T$ with parent map $p$ on its nonroot vertices. A forest $F$ on the same vertices starts with no edges. Each vertex has a real key.

- $\mathrm{LINK}(p(w),w)$ takes a nonroot vertex $w$ of $T$ such that both $w$ and $p(w)$ are roots in $F$. It assigns $w$ the key supplied at the link and inserts the edge from $p(w)$ to $w$ in $F$. The key is implicit in this notation.
- $\mathrm{EVAL}(v)$ returns $v$ if $v$ is a root in $F$. Otherwise it returns any vertex of least key among the [ancestors](../../../../graph-algorithms/traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) of $v$ in $F$, including $v$ but excluding the root of its component. It leaves the represented forest and keys unchanged.

## Depends on

- [Ancestor in a depth-first spanning forest](../../../../graph-algorithms/traversal-and-connectivity/strongly-connected-components/tree-ancestor.md)

## Sources

- L. Georgiadis, R. E. Tarjan and R. F. Werneck, [*Finding Dominators in Practice*](https://jgaa.info/index.php/jgaa/article/view/paper119), *Journal of Graph Algorithms and Applications* 10(1):69–94, 2006, §2.2, pp. 76–77 (the forest, $\mathrm{link}(w,x)$ with key $x$, and the choice of minimizer).
- T. Lengauer and R. E. Tarjan, [*A Fast Algorithm for Finding Dominators in a Flowgraph*](https://www.cs.princeton.edu/courses/archive/spr03/cs423/download/dominators.pdf), *ACM Transactions on Programming Languages and Systems* 1(1):121–141, 1979, §3, p. 128 (parent and child as the arguments of $\mathrm{LINK}$).
