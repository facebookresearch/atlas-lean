# Directed cuts and dijoins

In a finite directed graph, a directed cut (dicut) is the set of arcs entering a nontrivial vertex subset that has no outgoing arcs, and a dijoin is an arc subset meeting every directed cut, equivalently a set whose contraction makes the graph strongly connected.

Let $D = (V, A)$ be a finite directed graph (assuming $D$ is weakly connected when considering strong connectivity).

1. A nonempty proper subset $U \subsetneq V$ is a **directed cut shore** (or sink set) if $\delta^{\mathrm{out}}(U) = \emptyset$ and $\delta^{\mathrm{in}}(U) \ne \emptyset$; the arc set $\delta^{\mathrm{in}}(U)$ is called a **directed cut** (or **dicut**).
2. An arc subset $J \subseteq A$ is a **dijoin** (or **directed cut cover**) if $J \cap \delta^{\mathrm{in}}(U) \ne \emptyset$ for every directed cut $\delta^{\mathrm{in}}(U)$ of $D$.
3. Equivalently, when $D$ is weakly connected, $J \subseteq A$ is a dijoin if and only if contracting every arc of $J$ (equivalently, adding the reverse of every arc in $J$) yields a strongly connected directed graph.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. L. Lucchesi and D. H. Younger, "A minimax theorem for directed graphs", *Journal of the London Mathematical Society* (2) 17(3) (1978), 369–374, <https://doi.org/10.1112/jlms/s2-17.3.369>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §55.1, pp. 943–945, <https://link.springer.com/book/9783540443896>
