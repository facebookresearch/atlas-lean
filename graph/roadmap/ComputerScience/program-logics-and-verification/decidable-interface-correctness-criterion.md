# Decidable interface correctness criterion

For a finite machine and a finite user interface, the decision problem is to
check [Interface correctness](interface-correctness.md) given their composite
system explicitly. On failure the required witness is a path from the initial
pair to an error, blocking or augmenting state. The target is a search cost
linear in the number of composite states plus the number of transitions.

The search input is a directed adjacency graph: its vertices are the composite
states, and each state's list records one target per outgoing transition.
The search cost counts the operations of
[Breadth-first search with parent pointers](../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents.md)
and [Path reconstruction from BFS parents](../graph-algorithms/traversal-and-connectivity/breadth-first-search/path-to.md).

## Expansion

- Specify how the three kinds of offending state are represented and what it costs to test for them.
- Show that the decision procedure detects exactly the incorrect interfaces, with a path on failure and the stated bound on exploration.

## Depends on

- [User model and machine model composition](user-model-and-machine-model-composition.md)
- [Interface correctness](interface-correctness.md)
- [Directed adjacency graph](../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)
- [Breadth-first search with parent pointers](../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents.md)
- [Path reconstruction from BFS parents](../graph-algorithms/traversal-and-connectivity/breadth-first-search/path-to.md)

## Proof depends on

- [Breadth-first search with parents returns the ordinary BFS result](../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-ret.md)
- [BFS lists exactly the reachable vertices](../graph-algorithms/traversal-and-connectivity/breadth-first-search/order-mem-iff-reachable.md)
- [Linear bound on the cost of BFS with parents](../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-time-le.md)
- [Path reconstruction fails exactly at unreachable vertices](../graph-algorithms/traversal-and-connectivity/breadth-first-search/path-to-eq-none-iff.md)
- [Reconstructed BFS paths are shortest paths](../graph-algorithms/traversal-and-connectivity/breadth-first-search/path-to-spec.md)
- [Cost of path reconstruction for a reachable vertex](../graph-algorithms/traversal-and-connectivity/breadth-first-search/path-to-time.md)

## Sources

- M. Heymann and A. Degani, *Constructing Human-Automation Interfaces: A Formal Approach*, HCI-Aero 2002, “Formal Verification of Interfaces”, pp. 121–122 (correctness criterion and a path to an error in Figure 5, not a running time bound). <https://cdn.aaai.org/HCI/2002/HCI02-019.pdf>
- P. Morin, *Open Data Structures (in Java)*, edition 0.1G (2015 PDF), §1.4, pp. 18–19, and §12.3.1, pp. 256–258, Theorem 12.3 and the following two paragraphs (word-RAM time for adjacency-list search, reachability and the parent array variant, not the cost of testing interface states). <https://opendatastructures.org/ods-java.pdf>
