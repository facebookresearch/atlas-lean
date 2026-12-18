# Directed graph of a state of the search

Let $V$ be a set and let $\tau$ be a state of the [depth-first
search](depth-first-search-of-undirected-graph.md) on $V$: a numbering, a counter, a list of tree
arcs and a list of fronds. The directed graph of $\tau$ has vertex set $V$, and for all $v, w \in V$
it has an arc from $v$ to $w$ exactly when $\tau$ records the tree arc $v \to w$, that is, the pair
$(w, v)$ occurs in its list of tree arcs, or the frond $v \dashrightarrow w$, that is, the pair
$(v, w)$ occurs in its list of fronds.

## Sources

- derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165, April 1973 (§3, p. 10: the directed graph that a depth-first search makes of an undirected graph)](<https://hdl.handle.net/1813/6011>) and [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, proof of Theorem 1, p. 148: the directed graph of the tree arcs and fronds that the procedure DFS constructs) (not read; unverified)](<https://doi.org/10.1137/0201010>).
