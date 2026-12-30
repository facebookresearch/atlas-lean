# Chordal graphs are subtree intersection graphs

A finite simple undirected graph $G$ is [chordal](perfect-elimination-orders-and-chordal-graphs.md) if and only if it is isomorphic to the [intersection graph of a finite indexed family of nonempty subtrees](subtree-intersection-graph.md) of a finite nonempty undirected tree. The graph with no vertices is represented by the empty family on a one-vertex tree.

**Proof idea.** For a chordal graph, build a representation in reverse perfect elimination order, starting with an empty family on a one-vertex tree. When adding a vertex, its already represented neighbors form a clique. Their subtrees therefore share a point by the clique-number formula applied to that subfamily. If it has no neighbors, use any point of the host tree. Attach a fresh leaf at the chosen point, add that leaf to exactly the neighbors' subtrees, and represent the new vertex by the singleton at the fresh leaf. All previous intersections are preserved, and any two old subtrees extended to the leaf already met at its attachment point.

Conversely, root the host tree. Among the remaining subtrees, choose one whose closest vertex to the root has greatest depth. As in the rooted-tree argument for the clique-number formula, every remaining subtree that meets the chosen subtree contains that closest vertex. Thus its remaining neighbors form a clique. Repeating until none remain gives a perfect elimination order.

## Depends on

- [Perfect elimination orders and chordal graphs](perfect-elimination-orders-and-chordal-graphs.md)
- [Subtree intersection graph](subtree-intersection-graph.md)

## Proof depends on

- [Clique number equals maximum subtree load](clique-number-equals-maximum-subtree-load.md)

## Sources

- F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere under SSA Form,” *Proceedings of LCTES 2007*, 2007, pp. 103–112; [open author version](https://arxiv.org/html/0710.3642v1), §1.1 (subtree intersection graphs are chordal), §2, “Perfect graphs,” and §3, opening of Proof 3.7 (the converse, used as the subtree characterization).
- F. Gavril, “The intersection graphs of subtrees in trees are exactly the chordal graphs,” *Journal of Combinatorial Theory, Series B* 16(1), 1974, pp. 47–56 (not read; unverified), for the theorem.
- M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, Academic Press, 1980, Theorem 4.8 and p. 92 (not read; unverified), as cited in the article by Bouchez, Darte and Rastello: p. 92 in §1.1 and Theorem 4.8 at the opening of Proof 3.7.
