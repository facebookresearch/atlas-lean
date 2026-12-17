# Rose–Tarjan–Lueker lexicographic BFS recognizes chordal graphs

Rose, Tarjan and Lueker introduced lexicographic breadth-first search and showed that it recognizes chordal graphs in linear time: the reverse of its visiting order is a perfect elimination ordering exactly when the graph is chordal. A variant computes a minimal elimination ordering in $O(nm)$ time.

**Theorem (Rose, Tarjan and Lueker, 1976).** Let $G$ be a finite simple graph with $n \ge 1$ vertices and $m$ edges, given by adjacency lists. *Lexicographic breadth-first search* (LexBFS) assigns the numbers $n, n-1, \dots, 1$ to the vertices one at a time; each unnumbered vertex carries a label, the sequence of numbers of its already numbered neighbours in the order they were assigned (hence a decreasing sequence), and at each step the algorithm numbers an unnumbered vertex whose label is lexicographically largest, where a proper extension of a sequence counts as larger than the sequence itself. In terms of visiting times, this prefers the vertex whose earliest visited neighbours were visited earliest; it is not a rule favouring the most recently visited neighbour. LexBFS runs in $O(n + m)$ time by partition refinement. Let $\sigma = (v_1, \dots, v_n)$ be the order in which LexBFS numbers the vertices ($v_1$ receives $n$). Then $G$ is chordal if and only if the reverse order $(v_n, \dots, v_1)$ is a perfect elimination order, that is, for every $i$ the neighbours of $v_i$ among $v_1, \dots, v_{i-1}$ form a clique. Whether a given order is a perfect elimination order can be checked in $O(n + m)$ time, so chordality can be decided in $O(n + m)$ time. Moreover, a variant of the search (LEX M) computes in $O(n(m + 1))$ time an elimination order whose fill-in is minimal with respect to set inclusion.

## Expansion

The key property of a LexBFS order is the *four-point condition*: if $a <_\sigma b <_\sigma c$, $ac \in E$ and $ab \notin E$, then there is $d <_\sigma a$ with $db \in E$ and $dc \notin E$ (otherwise $c$ would have been preferred to $b$). If $G$ is chordal and some vertex has two non-adjacent earlier neighbors, repeated application of this condition produces an infinite descending sequence or a chordless cycle, a contradiction; conversely, every graph with a perfect elimination order is chordal. The linear-time implementation keeps an ordered partition of the unvisited vertices and refines it by the neighborhood of each newly visited vertex. The perfect elimination test checks, for each vertex, that its earlier neighbors other than the latest one are adjacent to that latest one, batching the adjacency tests. LEX M replaces adjacency by reachability through lower-labeled vertices and characterizes minimal triangulations by the absence of unnecessary fill edges.

The formal development consists of the four-point condition, the chordality characterization, the partition-refinement implementation and the linear-time test.

Key unstated prerequisites needed before this node is ready for formalization:

- Perfect elimination orders and the characterization of chordal graphs by their existence.
- The four-point (LexBFS) condition satisfied by every lexicographic breadth-first search order.
- Partition refinement data structures supporting refinement by a vertex neighborhood in time proportional to its degree.
- Fill-in of an elimination order and the characterization of minimal elimination orders by fill paths through lower-numbered vertices.

## Depends on

- [Perfect elimination orders and chordal graphs](../../programming-language-semantics/register-allocation/perfect-elimination-orders-and-chordal-graphs.md)

## Proof depends on

- [Perfect elimination orders and chordal graphs](../../programming-language-semantics/register-allocation/perfect-elimination-orders-and-chordal-graphs.md)

## Sources

- D. J. Rose, R. E. Tarjan and G. S. Lueker, "Algorithmic aspects of vertex elimination on graphs", SIAM Journal on Computing 5(2) (1976), 266–283, [https://doi.org/10.1137/0205021](https://doi.org/10.1137/0205021) (lexicographic breadth-first search with its labelling convention, the perfect-elimination characterization of chordality and the linear-time test, and the LEX M algorithm for minimal elimination orderings, stated in Section 1 and proved in the sections on lexicographic search).
