# Result of the depth-first search from a start vertex

Let $V$ be a set with decidable equality, let $A$ be a [directed adjacency
graph](../../traversal-and-connectivity/adjacency-list/directed-adjacency.md) on $V$, with adjacency
list $A(x)$ for each $x \in V$, let $s \in V$ and let $\tau$ be a state of the depth-first search on
$V$, made of a numbering $\mathrm{NUMBER}$, a counter, a list of tree arcs and a list of fronds.
Then $\tau$ is a result of the depth-first search of $A$ from $s$ when the call
$\mathrm{DFS}(s, 0)$, with $0$ standing for no vertex, started in the initial state returns in
$\tau$; in the initial state $\mathrm{NUMBER}(x) = 0$ for every $x \in V$, the counter is $0$, and
there are no tree arcs and no fronds.

A state of the depth-first search on $V$ consists of four components:

- a numbering $\mathrm{NUMBER}$, which assigns a natural number to each vertex, the value $0$
  standing for a vertex that has not been numbered;
- a counter $i$, a natural number;
- a finite list of ordered pairs of vertices, the tree arcs built so far in the order in which they
  were built, a tree arc $v \to w$ being recorded as the pair $(w, v)$;
- a finite list of ordered pairs of vertices, the fronds built so far in the order in which they
  were built, a frond $v \dashrightarrow w$ being recorded as the pair $(v, w)$.

A state imposes no condition relating its components.

The calls $\mathrm{DFS}(v, u)$ and the scans of lists of vertices by such calls are the least
relations closed under the following five rules. In them $v \in V$; $u$, the father of $v$ in the
call, is either a vertex of $V$ or the value $0$, which stands for no vertex and counts as different
from every vertex; $L$ is a finite list of vertices; $\sigma$, $\rho$ and $\tau$ are states; and in
the four rules of the scan, $\mathrm{NUMBER}$ is read in the state $\sigma$ in which the scan of the
list at hand starts.

- The call $\mathrm{DFS}(v, u)$ started in $\sigma$ returns in $\tau$ when the scan of the whole
  list $A(v)$ by the call $\mathrm{DFS}(v, u)$, started in the state obtained from $\sigma$ by
  setting both the counter and $\mathrm{NUMBER}(v)$ to $i + 1$, where $i$ is the counter of
  $\sigma$, ends in $\tau$.
- The scan of the empty list started in $\sigma$ ends in $\sigma$.
- If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) = 0$, the call
  $\mathrm{DFS}(w, v)$ started in the state obtained from $\sigma$ by adding the tree arc
  $v \to w$ at the end of its list of tree arcs returns in a state $\rho$, and the scan of $L'$ by
  the call $\mathrm{DFS}(v, u)$ started in $\rho$ ends in $\tau$, then the scan of $L$ started in
  $\sigma$ ends in $\tau$.
- If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$,
  $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, and the scan of $L'$ started in the
  state obtained from $\sigma$ by adding the frond $v \dashrightarrow w$ at the end of its list of
  fronds ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in $\tau$.
- If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$, it is not the
  case that both $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, and the scan of $L'$
  started in $\sigma$ ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in $\tau$.

## Remarks

Other pages state these related results. [Directed graph of a state of the
search](directed-graph-of-a-search-state.md) defines the directed graph of the tree arcs and fronds
of a state. [The procedure DFS and left-first depth-first
search](dfs-procedure-and-left-first-search.md) states that, for a connected simple graph, an
[adjacency structure](adjacency-structure-of-a-simple-graph.md) of it and a start vertex $s$, the
depth-first search from $s$ has a result, and that every result numbers the vertices in the
discovery order of the [left-first depth-first
search](../../traversal-and-connectivity/depth-first-search/dfs.md) from $s$ and lists its tree arcs
as that search lists its (child, parent) pairs.

## Sources

- derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165, April 1973 (§3, p. 12: the start of the search)](<https://hdl.handle.net/1813/6011>) and [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS) (not read; unverified)](<https://doi.org/10.1137/0201010>).
- For the state, the calls and the scans: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165, April 1973 (§3, pp. 11–12: the procedure DFS)](<https://hdl.handle.net/1813/6011>) and [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS) (not read; unverified)](<https://doi.org/10.1137/0201010>).
