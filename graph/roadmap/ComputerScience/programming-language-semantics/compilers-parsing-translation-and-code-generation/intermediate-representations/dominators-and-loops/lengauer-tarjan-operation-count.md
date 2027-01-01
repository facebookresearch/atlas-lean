# Counting LINK and EVAL calls in the Lengauer–Tarjan algorithm

Let $G=(V,E,r)$ be a flowgraph with $n\ge 2$ vertices and $m$ edges. Number the vertices in depth-first order from $r$ and write $p(w)$ for the parent of $w\ne r$ in the search tree. Use [LINK and EVAL](link-and-eval-for-tree-path-minima.md) on this tree with initial key $\mathrm{semi}(v)=v$ for each vertex $v$, identified with its number. Each vertex also has an initially empty bucket.

Process the vertices $w\ne r$ in decreasing order:

1. Call $\mathrm{EVAL}(v)$ for every edge $(v,w)$. Set $\mathrm{semi}(w)$ to the least key of the returned vertices, as in the [semidominator computation](computing-semidominators.md).
2. Put $w$ in the bucket indexed by $\mathrm{semi}(w)$ and call $\mathrm{LINK}(p(w),w)$ with key $\mathrm{semi}(w)$.
3. Empty the bucket of $p(w)$. For each vertex $z$ removed, call $\mathrm{EVAL}(z)$ to obtain the minimizing vertex in the [immediate dominator rule](immediate-dominators-from-semidominators.md) for $z$.

Resolve the resulting references to immediate dominators in increasing order of vertex number.

This algorithm makes $n-1$ calls to $\mathrm{LINK}$ and at most $m+n-1$ calls to $\mathrm{EVAL}$: at most $m$ in the predecessor scans and $n-1$ in the bucket scans. All work outside these calls, including the initial search and the final pass, takes $O(m+n)$ time with adjacency lists.

## Depends on

- [LINK and EVAL for tree-path minima](link-and-eval-for-tree-path-minima.md)
- [Computing semidominators from edges and ancestors](computing-semidominators.md)
- [Immediate dominators from semidominators](immediate-dominators-from-semidominators.md)

## Proof depends on

- [Exact transition count of depth-first search](../../../../graph-algorithms/traversal-and-connectivity/depth-first-search/dfs-exact-steps.md)
- [In preorder, a DFS parent precedes its child](../../../../graph-algorithms/traversal-and-connectivity/depth-first-search/parent-before-child.md)
- [The semidominator is a proper tree ancestor](the-semidominator-is-a-proper-tree-ancestor.md)

## Sources

- T. Lengauer and R. E. Tarjan, [*A Fast Algorithm for Finding Dominators in a Flowgraph*](https://www.cs.princeton.edu/courses/archive/spr03/cs423/download/dominators.pdf), *ACM Transactions on Programming Languages and Systems* 1(1):121–141, 1979, §3, pp. 127–129 (arrays, predecessor and bucket loops, operation counts and remaining work), Appendix B, pp. 139–140 (order of the calls).
