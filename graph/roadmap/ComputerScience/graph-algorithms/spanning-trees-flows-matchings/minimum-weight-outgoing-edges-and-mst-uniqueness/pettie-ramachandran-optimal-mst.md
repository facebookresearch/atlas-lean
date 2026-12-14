# Pettie–Ramachandran optimal minimum spanning tree algorithm

Pettie and Ramachandran give a deterministic minimum spanning tree algorithm whose running time is within a constant factor of the decision-tree complexity of the problem, the least number of edge-weight comparisons that must be made, even though that function is not known explicitly.

**Theorem (Pettie and Ramachandran, 2002).** For integers $n \ge 1$ and $m \ge 0$, let $T^{\ast}(m, n)$ be the maximum, over all graphs $G$ with $n$ vertices and $m$ edges, of the minimum depth of a decision tree that computes a minimum spanning forest of $G$ for every assignment of real weights to its edges, where each internal node of the tree compares the weights of two edges. There is a deterministic algorithm that, for every undirected graph with $n$ vertices and $m$ edges given by adjacency lists, with real edge weights accessed only through pairwise comparisons, computes a minimum spanning forest in time

$$
O\big(T^{\ast}(m, n) + m + n\big),
$$

and it can be implemented on a pointer machine. The additive $m + n$ accounts for reading the input and writing the output, which a decision tree does not charge (for instance $T^{\ast}(1, n) = 0$). Thus the running time is optimal among comparison-based algorithms up to a constant factor and the input/output cost. Since $T^{\ast}(m, n)$ maximizes over all graphs with $n$ vertices and $m$ edges, the theorem does not assert optimality on each fixed graph topology. The source records the bound $T^{\ast}(m,n) = O(m\,\alpha(m,n))$, with $\alpha$ an inverse of Ackermann's function, while the exact growth of $T^{\ast}$ is unknown.

## Expansion

The algorithm first applies a constant number of Borůvka-type contraction phases and then partitions the graph, using soft heaps, into subproblems on at most $r = O(\log^{(3)} n)$ vertices each (with a small set of corrupted edges whose removal keeps the minimum spanning forest correct up to a final linear-time step). Because $r$ is so small, optimal decision trees for all graphs on at most $r$ vertices can be precomputed by brute force in $o(n)$ time and then applied to every subproblem, which costs at most a constant times $T^{\ast}$ of the original instance. The pieces are combined by the cut and cycle properties together with a linear-time minimum spanning forest verification step and Borůvka contractions; a recurrence analysis shows that the total time is $O(T^{\ast}(m,n))$.

The key facts to formalize are the cut property, the cycle property, the soft-heap partitioning lemma and the subadditivity of the decision-tree complexity over the partition.

Relation to earlier work: classical bounds on comparison-based minimum spanning forest algorithms, such as Chazelle's $O(m\,\alpha(m, n))$ algorithm, give upper bounds on $T^{\ast}$ but are not optimality statements; the theorem above is the optimality statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Cut property: a minimum-weight edge leaving a vertex set that no chosen edge crosses extends the chosen edges to a minimum spanning forest.
- Cycle property: a strictly heaviest edge on a cycle lies in no minimum spanning forest.
- Soft heaps (Chazelle) with error rate $\varepsilon$ and their use to partition a graph into small contractible subgraphs with few corrupted edges.
- Decision-tree complexity of MST: $T^{\ast}$ is subadditive over vertex-disjoint pieces and optimal decision trees for graphs with $r$ vertices can be found by exhaustive search.
- Linear-time verification of a minimum spanning forest (Komlós; Dixon–Rauch–Tarjan; King).

## Depends on

- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)

## Proof depends on

- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)
- [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md)

## Sources

- S. Pettie and V. Ramachandran, "An optimal minimum spanning tree algorithm", Journal of the ACM 49(1) (2002), 16–34, [https://doi.org/10.1145/505241.505243](https://doi.org/10.1145/505241.505243) (main theorem, the deterministic algorithm with running time proportional to the decision-tree complexity, with its decision-tree model and the pointer-machine implementation, stated in Section 1).
