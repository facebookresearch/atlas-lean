# The procedure DFS and left-first depth-first search

Hopcroft and Tarjan state that the procedure DFS performs a depth-first search of any undirected
graph, and that on a connected undirected graph with $n$ vertices it numbers the vertices
$1, 2, \dots, n$ in the order in which the search reaches them; in the form stated here: let $V$ be
a set with decidable equality and a hash function, let $G$ be a connected simple graph on $V$, let
$A$ be a [directed adjacency
graph](../../traversal-and-connectivity/adjacency-list/directed-adjacency.md) on $V$ that is an
[adjacency structure](adjacency-structure-of-a-simple-graph.md) of $G$, and let $s \in V$; then the
[depth-first search](depth-first-search-of-undirected-graph.md) of $A$ from $s$ has a result, and
every result $\tau$ satisfies the following two conditions, in which the left-first search is the
[left-first depth-first search](../../traversal-and-connectivity/depth-first-search/dfs.md) of $A$
from the list of roots consisting of $s$ alone.

1. Every $v \in V$ occurs in the list of the vertices in the order in which the left-first search
   discovers them, and $\mathrm{NUMBER}(v) = k + 1$ for the numbering $\mathrm{NUMBER}$ of
   $\tau$, where $k$ is the position of the first occurrence of $v$ in that list, counted from
   $0$.
2. The list of tree arcs of $\tau$, in which each tree arc $v \to w$ is recorded as the pair
   $(w, v)$ and the arcs appear in the order in which they were built, equals the list of
   (child, parent) pairs that the left-first search records, in the order in which it records
   them.

## Sources

- [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165, April 1973 (§3, pp. 10–12)](<https://hdl.handle.net/1813/6011>). The report gives the procedure DFS, which numbers the vertices from $1$ in the order in which the search reaches them (p. 11), and states as its Lemma 3 that the procedure carries out a depth-first search, referring the proof to Tarjan's article on depth-first search, its reference [6] (p. 12). The source does not prove the form stated here, which compares the procedure with the left-first depth-first search of the adjacency structure and with the (child, parent) pairs that this search records. Tarjan's article gives the procedure DFS and its numbering of the vertices in the order in which the search reaches them in [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, proof of Theorem 1, p. 148) (not read; unverified)](<https://doi.org/10.1137/0201010>).
