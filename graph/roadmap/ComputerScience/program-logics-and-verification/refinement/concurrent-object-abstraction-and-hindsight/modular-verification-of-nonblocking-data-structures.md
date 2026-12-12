# Modular verification of non-blocking data structures

Lock-free non-blocking data structures—exemplified by the Treiber concurrent stack using atomic compare-and-swap (`CAS`)—admit modular proofs in concurrent separation logic with shared invariants and logically atomic specifications, decoupling client reasoning from internal retry loops and memory ownership transfer.

Under an ABA-free heap model (ensured by tracing garbage collection or monotonically versioned pointers), each stack node is governed by a shared invariant owning the linked list from the top pointer `Head` down to `null`, while transferring ownership of pushed or popped payload cells cleanly between client thread footprints and the shared stack invariant at the unique successful `CAS` instruction. Using logically atomic triples (or rely-guarantee separation logic with abstract state updates):

1. every thread-local step preserves the shared list invariant and memory safety without locking;
2. every successful `CAS` in `push` or `pop` atomically updates the abstract mathematical stack sequence while transferring payload ownership across the client-module boundary;
3. failed `CAS` attempts leave the abstract stack unchanged and preserve the loop invariant for retry.

Consequently, the implementation satisfies a reusable logically atomic stack specification that composes modularly with arbitrary separation-logic clients and entails linearizability.

## Depends on

- [Correctness of the Treiber stack](../../../concurrent-systems-and-protocols/shared-memory-objects/correctness-of-the-treiber-stack.md)
- [Logically atomic triples](../../concurrency-logics/invariants-and-logical-atomicity/logically-atomic-triples.md)
- [Linearizability and observational refinement equivalence](linearizability-and-observational-refinement-equivalence.md)

## Proof depends on

- [Correctness of the Treiber stack](../../../concurrent-systems-and-protocols/shared-memory-objects/correctness-of-the-treiber-stack.md)
- [Logically atomic triples](../../concurrency-logics/invariants-and-logical-atomicity/logically-atomic-triples.md)
- [Linearizability and observational refinement equivalence](linearizability-and-observational-refinement-equivalence.md)

## Sources

- V. Vafeiadis, "Automatically Proving Linearizability", *Proceedings of CAV 2010*, LNCS 6174, Springer, 2010, pp. 450–464, [DOI 10.1007/978-3-642-14295-6_40](https://doi.org/10.1007/978-3-642-14295-6_40), Sections 2–4.
- A. Turon, J. Thamsborg, A. Ahmed, L. Birkedal and D. Dreyer, "Logical Relations for Fine-Grained Concurrency", *Proceedings of POPL 2013*, ACM, 2013, pp. 343–356, [DOI 10.1145/2429069.2429111](https://doi.org/10.1145/2429069.2429111), Section 5.
