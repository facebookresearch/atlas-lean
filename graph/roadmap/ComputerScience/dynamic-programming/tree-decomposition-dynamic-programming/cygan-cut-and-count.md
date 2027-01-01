# Cut & Count theorem: single-exponential treewidth algorithms for connectivity problems

Global connectivity problems, such as Hamiltonian Cycle, Steiner Tree, Feedback Vertex Set, and Connected Vertex Cover, can be solved in randomized single-exponential time $c^t \cdot n^{O(1)}$ parameterized by treewidth $t$, breaking the classical $t^{O(t)}$ partition-table barrier.

**Theorem (Cygan, Nederlof, Pilipczuk, Pilipczuk, van Rooij, and Wojtaszczyk, 2011/2022).** Given an $n$-vertex graph $G$ together with a tree decomposition of width $t$, there exist Monte Carlo randomized algorithms running in time $c^t \cdot n^{O(1)}$ (with constant base $c$ depending only on the problem) that decide:

- **Connected Vertex Cover** in time $O^*(3^t)$ (Theorem 1.1 and Table I);
- **Steiner Tree** in time $O^*(3^t)$ (Table I);
- **Feedback Vertex Set** in time $O^*(3^t)$ (Table I);
- **Hamiltonian Cycle** in time $O^*(4^t)$ (Table I, as Longest Path / Cycle).

All algorithms achieve constant one-sided error probability by combining the Isolation Lemma with counting consistent cuts modulo $2$.

## Depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Isolation lemma](../../../Combinatorics/probabilistic-combinatorics/isolation-lemma.md)
- [Nice tree decompositions](nice-tree-decomposition.md)

## Expansion

Formalize the Cut & Count framework: (1) assign independent uniformly random integer weights $w : U \to [2|U|]$ to ground elements and apply the Mulmuley–Vazirani–Vazirani Isolation Lemma ([Isolation lemma](../../../Combinatorics/probabilistic-combinatorics/isolation-lemma.md)) so that if any solution exists, then with probability at least $1/2$ the solution of least weight is unique, and hence there is a weight $W$ with a unique solution of weight $W$; (2) replace the global connectivity constraint (a spanning subgraph $H$ is connected) by counting *consistent cuts* $(V_1, V_2)$ with a fixed root $r \in V_1$ and no edges of $H$ crossing $(V_1, V_2)$: a subgraph with $\mathrm{cc}(H)$ connected components admits $2^{\mathrm{cc}(H) - 1}$ consistent cuts, which is odd if and only if $\mathrm{cc}(H) = 1$, so counting pairs $(H, (V_1, V_2))$ modulo $2$ cancels all disconnected subgraphs; and (3) perform single-exponential dynamic programming over a nice tree decomposition ([Nice tree decompositions](nice-tree-decomposition.md)) of width $t$, counting modulo $2$ separately for each total weight and each local state of a bag. The state contains the side of the cut for each vertex of the bag and whatever else the problem needs locally, for Hamiltonian Cycle the degrees in the partial solution. The weights have to be kept apart, since two solutions of different weights would cancel in a joint count modulo $2$.

## Sources

- M. Cygan, J. Nederlof, M. Pilipczuk, M. Pilipczuk, J. M. M. van Rooij, and J. O. Wojtaszczyk, "Solving connectivity problems parameterized by treewidth in single exponential time", *ACM Transactions on Algorithms* 18(2) (2022), Article 17 (conference version: *FOCS 2011*, 150–159, Theorem 1.1 and Table I).
