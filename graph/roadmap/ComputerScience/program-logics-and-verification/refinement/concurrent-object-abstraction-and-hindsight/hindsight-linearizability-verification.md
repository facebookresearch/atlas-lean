# Hindsight linearizability verification

*Hindsight linearizability* verifies optimistic and lock-free concurrent data structures—such as optimistic and lazy concurrent sets—without fixing static linearization points in advance, by proving a *hindsight lemma* showing that any link traversal observed by a thread witnesses a past state during its operation in which the target node was sequentially reachable.

Consider an optimistic concurrent set implementation supporting wait-free `contains` traversals alongside fine-grained mutators `add` and `remove` that preserve structural invariants (such as sorted keys and non-recycling of marked/deleted links). A *hindsight lemma* establishes that if a traversal starting from `head` follows a sequence of pointer dereferences $n_0 \to n_1 \to \dots \to n_k$ over an interleaved execution interval $[t_0, t_k]$—even when earlier nodes on the path were unlinked before $t_k$—then there exists an instant $t \in [t_0, t_k]$ at which $n_k$ was reachable from `head` in the single atomic heap state at time $t$.

Combining this temporal-reachability property with atomic effect invariants for mutators guarantees that every completed `contains` call can be linearized retroactively at $t \in [t_0, t_k]$, establishing full linearizability without prophecy variables or global history instrumentation.

## Depends on

- [Linearizable histories](../../../concurrent-systems-and-protocols/linearizability/linearizable.md)
- [Observational refinement of concurrent objects](observational-refinement-of-concurrent-objects.md)

## Proof depends on

- [Linearizable histories](../../../concurrent-systems-and-protocols/linearizability/linearizable.md)
- [Observational refinement of concurrent objects](observational-refinement-of-concurrent-objects.md)

## Sources

- R. Meyer, T. Wies and S. Wolff, "A Concurrent Program Logic with a Future and History", *Proceedings of the ACM on Programming Languages* 6(OOPSLA2), 2022, Article 174, [DOI 10.1145/3563337](https://doi.org/10.1145/3563337), Sections 2 and 6.
- H. Liang and X. Feng, "Modular Verification of Linearizability with Non-Fixed Linearization Points", *Proceedings of PLDI 2013*, ACM, 2013, pp. 459–470, [DOI 10.1145/2491956.2462189](https://doi.org/10.1145/2491956.2462189), Sections 3–4.
