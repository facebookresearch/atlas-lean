# Union-Find decoder for surface codes and almost-linear decoding complexity

The Delfosse–Nickerson Union-Find decoder grows odd-parity syndrome clusters into a spanning forest and solves the resulting erasure problem by peeling; on any distance-$d$ surface code of $n$ qubits, it corrects every combination of $t$ erasures and $s$ Pauli errors with $t + 2s < d$ in worst-case time $O(n\,\alpha(n))$, where $\alpha$ is the inverse Ackermann function.

Let $\mathcal{C}$ be a planar or toric surface code of distance $d \ge 2$ on $n$ physical qubits, and let a qubit error pattern consist of a known set of $t \ge 0$ erased qubits together with $s \ge 0$ unknown $X$ (or $Z$) Pauli errors on the remaining qubits.

(Delfosse–Nickerson 2021, Theorem 1 and Section 4)

**(1) Combined erasure and Pauli error correction guarantee.** Starting from the syndrome vertices and erased edges, the Union-Find decoder alternates *syndrome validation* (growing odd-parity clusters by half-edge steps and merging colliding clusters via a disjoint-set Union-Find data structure until every connected component has even syndrome parity) with the linear-time *peeling decoder* on a spanning forest of the validated clusters. Whenever

$$
t + 2 s < d,
$$

the decoder is guaranteed to return a correction operator equivalent to the true error up to stabilizers (in particular, correcting every pure Pauli error of weight $s \le \lfloor (d - 1)/2 \rfloor$ and every pure erasure of weight $t \le d - 1$).

**(2) Almost-linear worst-case time complexity.** Implementing cluster merges and parity tracking with path compression and union by rank processes all $O(n)$ edges and syndrome checks in worst-case time $O(n\,\alpha(n))$, where $\alpha(n)$ is the inverse Ackermann function—improving substantially on $O(n^3)$ naive matching while retaining a depolarizing/phenomenological threshold near that of minimum-weight perfect matching.

## Proof sketch

Every cluster grown during syndrome validation has diameter at most twice the sum of the weights of the errors inside it (each growth step increases cluster diameter by $1$ while merging pairs of odd-parity syndromes or absorbing erased edges). If the true error has $t$ erasures and $s$ Pauli errors with $t + 2s < d$, then no validated cluster can wrap around a homologically nontrivial cycle of length $\ge d$, so the union of all validated clusters contains no nontrivial logical operator; consequently, the linear-time peeling decoder on any spanning forest of the validated cluster graph finds a valid correction in the same homology class as the true error (Theorem 1). Because each edge is added at most once and each vertex participates in $O(1)$ union/find operations, the Tarjan–van Leeuwen bound gives total running time $O(n\,\alpha(n))$.

## Depends on

- [Planar surface code](../topological-codes/planar-surface-code.md)
- [Toric code](../topological-codes/toric-code.md)
- [Tarjan–van Leeuwen bound for union by rank with path compression](../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/run-empty-cost-le-inverse-ackermann.md)

## Proof depends on

- [Toric code](../topological-codes/toric-code.md)
- [Tarjan–van Leeuwen bound for union by rank with path compression](../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/run-empty-cost-le-inverse-ackermann.md)

## Sources

- N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological codes*, Quantum 5 (2021), 595, Theorem 1 and Section 4 (arXiv:1709.06218v3). <https://doi.org/10.22331/q-2021-12-02-595>
