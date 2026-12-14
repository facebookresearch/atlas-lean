# Tarjan's biconnectivity algorithm

Let $G$ be an undirected graph with vertex set $V$. The page assumes that $G$ has finitely many
vertices and that each edge joins two distinct vertices. $G$ is given by an adjacency structure:
each vertex $v$ has an ordered list of the vertices $w$ with $(v, w)$ an edge of $G$, so that each
edge is listed once for each of its ends, as in a
[directed adjacency graph](../../traversal-and-connectivity/adjacency-list/directed-adjacency.md).
The biconnectivity algorithm keeps a counter $i$, values $\mathrm{NUMBER}(v)$ and
$\mathrm{LOWPT}(v)$, a stack of edges and a list of components, each a set of edges. It sets
$i := 0$, empties the edge stack and, for each vertex $w$ in turn that is not yet numbered, calls
$\mathrm{BICONNECT}(w, 0)$.

The call $\mathrm{BICONNECT}(v, u)$, in which $u$ is the father of $v$ (and $0$, no vertex, for a
call made by the outer loop), sets $\mathrm{NUMBER}(v) := i := i + 1$ and
$\mathrm{LOWPT}(v) := \mathrm{NUMBER}(v)$, then takes the vertices $w$ of the adjacency list of
$v$ in order:

- if $w$ is not yet numbered, it pushes $(v, w)$ on the edge stack, calls
  $\mathrm{BICONNECT}(w, v)$ and sets $\mathrm{LOWPT}(v) := \min(\mathrm{LOWPT}(v), \mathrm{LOWPT}(w))$;
  then, if $\mathrm{LOWPT}(w) \ge \mathrm{NUMBER}(v)$, it starts a new component and, while the
  top edge $(u_1, u_2)$ of the stack has $\mathrm{NUMBER}(u_1) \ge \mathrm{NUMBER}(w)$, pops that
  edge and adds it to the component, and finally pops $(v, w)$ and adds it to the component;
- otherwise, if $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, it pushes $(v, w)$ on the
  edge stack and sets $\mathrm{LOWPT}(v) := \min(\mathrm{LOWPT}(v), \mathrm{NUMBER}(w))$.

The output is the list of components, in the order in which they are started; the source calls
each of them a biconnected component.

## Remarks

The source's undirected graphs have edges that are "unordered pairs of vertices" (p. 146). The page
adds the assumptions that $V$ is finite and that the two ends of each edge are distinct.

## Depends on

- [Directed adjacency graph](../../traversal-and-connectivity/adjacency-list/directed-adjacency.md),
  for the adjacency structure

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, Definition 1 (adjacency structures), p. 147; §3, the procedure BICONNECT,
  pp. 151–153.
