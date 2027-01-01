# Adjacency structure of a simple graph

Let $V$ be a set, let $G$ be a simple graph on $V$, that is, an undirected graph whose edges are
unordered pairs of distinct vertices, no pair occurring twice, and let $A$ be a [directed adjacency
graph](../../traversal-and-connectivity/adjacency-list/directed-adjacency.md) on $V$: a list of the
elements of $V$, each occurring exactly once, together with a finite list $A(v)$ of elements of $V$
for each $v \in V$. Then $A$ is an adjacency structure of $G$ when, for every $v \in V$, no element
occurs twice in $A(v)$, and, for all $v, w \in V$, $w$ occurs in $A(v)$ if and only if $v$ and $w$
are adjacent in $G$.

## Sources

- derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165, April 1973 (§3, pp. 9–10: adjacency lists and adjacency structures)](<https://hdl.handle.net/1813/6011>), [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into Triconnected Components*, Cornell University TR 74-197, February 1974 (p. 10: adjacency lists and adjacency structures)](<https://hdl.handle.net/1813/6037>) and [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, Definition 1, p. 147: adjacency lists and adjacency structures) (not read; unverified)](<https://doi.org/10.1137/0201010>).
