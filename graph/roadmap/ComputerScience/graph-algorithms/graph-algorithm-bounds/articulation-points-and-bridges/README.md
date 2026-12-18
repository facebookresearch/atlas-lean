# Articulation points and bridges via depth-first search

One depth-first search can report the articulation points, bridges and biconnected components
of a finite simple undirected graph in linear time. The search directs the edges of each
connected component into a palm tree. A tree arc leads to a newly discovered vertex.
A frond leads back to an ancestor. LOWPT records the earliest discovery number reachable
by following zero or more tree arcs and then at most one frond. The search and stack
algorithm follow Tarjan (§§1–3). The root test and the spanning tree criteria for bridges
follow Erickson (Chapter 6, Exercises 4 and 5).

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md)
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md)
- [Directed graph of a state of the search](directed-graph-of-a-search-state.md)
- [The procedure DFS and left-first depth-first search](dfs-procedure-and-left-first-search.md)
- [Palm tree](palm-tree.md)
- [Vertices numbered during a depth-first call are descendants of its vertex](dfs-call-numbers-only-descendants.md)
- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md)
- [Depth-first search directs each edge in one and only one direction](dfs-directs-each-edge-once.md)
- [In depth-first search, proper ancestors are numbered first](ancestors-are-numbered-first.md)
- [Depth-first search of an undirected graph takes linear time](dfs-of-undirected-graph-linear-time.md)
- [Articulation point](articulation-point.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [Paths in a graph pass through a common ancestor in its palm tree](path-contains-common-ancestor.md)
- [A root that is an articulation point has at least two tree arcs](root-articulation-point-has-two-tree-arcs.md)
- [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md)
- [The root of a depth-first search is an articulation point iff at least two tree arcs leave it](root-is-articulation-point-iff-two-tree-arcs.md)
- [Recurrence for LOWPT](lowpt-recurrence.md)
- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)
- [The biconnectivity algorithm runs in linear time and space](biconnectivity-algorithm-linear-time.md)
- [Every bridge of a connected graph is an edge of every spanning tree](every-bridge-is-in-every-spanning-tree.md)
- [A tree edge is a bridge iff it is the only edge leaving its subtree](tree-edge-is-bridge-iff-only-edge-leaving-subtree.md)
- [The LOWPT test for a nonroot articulation point](nonroot-articulation-point-iff-lowpt.md)
- [A tree edge is a bridge iff the child's LOWPT exceeds the parent's number](bridge-iff-lowpt-above-parent.md)
- [Biconnected components as classes of edges](biconnected-edge-classes.md)
- [The biconnected components partition the edges](biconnected-edge-partition.md)
- [Tarjan's biconnectivity algorithm returns the edge classes](biconnectivity-algorithm-correct.md)
- [Reporting articulation points, bridges and biconnected components in linear time](reporting-cuts-and-components-in-linear-time.md)

## The two LOWPT tests

The difference between the tests occurs at equality. If the LOWPT of a child $v$ equals
the number of its parent $a$, a frond from the subtree of $v$ reaches $a$ but none reaches
a proper ancestor of $a$. The tree edge is then on a cycle. If $a$ is not the root, deleting
$a$ separates that subtree from the parent of $a$. The root has its own test, which counts
its children.

In Erickson, Chapter 6, Exercise 4(b)ii (p. 246), the printed condition that some descendant
of each child is adjacent to a proper ancestor of the vertex describes when the nonroot
vertex is **not** a cut vertex. Mehlhorn's low point (definition before Lemma 3, p. 35)
also counts the tree edge back to the parent. His equality test in Lemma 3(b), p. 35,
corresponds to the non-strict articulation test with the LOWPT convention used here.

## Edge and vertex conventions

The components here are sets of edges. Tarjan defines them by a common cycle
(§3, Lemma 3, p. 150) (not read; unverified). With this convention, each bridge forms
a component by itself and an isolated vertex contributes no component.
Mehlhorn (§4.6, pp. 33–34) uses maximal connected subgraphs
that stay connected on deleting any one vertex and gives the partition of the edges.
Program 15 and Theorem 3 (p. 37) report the components as sets of vertices.

## Reporting the three outputs

The outer loop starts a search at each vertex that is still unnumbered. In each search
tree the tests use the same discovery numbers as the edge stack. The output consists of
two sets, the articulation points and the bridges, and a list of edge classes. The
random-access time bound includes all three outputs. Erickson, Chapter 6, Exercises 4(c)
and 5(d) (p. 246), ask for the reporting algorithms. Mehlhorn's Theorem 3 (p. 37) gives
the linear time bound for Program 15.

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>, §3, Lemma 3, p. 150 (not read;
  unverified)
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 4th ed.,
  MIT Press, 2022 (not read; unverified)
- J. Erickson, *Algorithms*, 1st paperback edition, 13 June 2019, CC BY 4.0, read in the author's
  PDF at <https://jeffe.cs.illinois.edu/teaching/algorithms/>: Chapter 6, Exercises 4 and 5,
  pp. 245–246
- K. Mehlhorn, *Data Structures and Algorithms 2: Graph Algorithms and NP-Completeness*, EATCS
  Monographs on Theoretical Computer Science, Springer, 1984, read in the author's typeset version
  of Chapter 4 (version 19.10.99) at <https://people.mpi-inf.mpg.de/~mehlhorn/DatAlgbooks.html>:
  §4.6, the definition of biconnected components, p. 33, the partition of the edges, pp. 33–34,
  the low point and Lemma 3, pp. 35–36, and Program 15 and Theorem 3, p. 37, of that version

Further leads for the two tests, all unverified, are the end-of-chapter problems in the
chapter on elementary graph algorithms of Cormen, Leiserson, Rivest and Stein, 4th ed.
(not read; unverified), §5.3 of Aho, Hopcroft and Ullman, *The Design and Analysis of Computer
Algorithms*, Addison-Wesley, 1974 (not read; unverified), Exercise 3.31 of Dasgupta,
Papadimitriou and Vazirani, *Algorithms*, McGraw-Hill, 2008 (not read; unverified), and
R. E. Tarjan, "A note on finding the bridges of a graph", *Information Processing Letters*
2(6) (1974), 160–161 (not read; unverified).
