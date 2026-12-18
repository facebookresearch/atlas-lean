# Payload convergence of state-based CRDT histories with payload-preserving queries

A monotonic semilattice state-based object has strongly eventually consistent payload histories when
eventual delivery and method termination hold. Every replica starts at the object's initial state.
Each step is a no-op with unchanged payload and no deliveries, a local update with a singleton
delivery, or a merge with an earlier replica snapshot that delivers exactly that snapshot's
cumulative occurrences. A local update's recorded pre-state is its actual current state and its
post-state is computed by the object's recorded update method, including its arguments. Each
occurrence has a fixed origin replica and tick, and is fresh across all replicas before that tick,
so its ID cannot identify two update executions, including simultaneous executions at distinct
replicas.

These execution constraints imply that every snapshot payload is the least upper bound of
the common initial state and the payloads produced by its delivered update occurrences.
Consequently, equal delivered sets imply equal payload states, even at different ticks.
Deliveries are counted strictly before the snapshot tick. Eventual delivery concerns correct
replicas; termination concerns every started method, with no correctness guard.

Payload changes in this model are only updates and merges. Queries are observations; a query
execution can be represented by a no-op only if it leaves the payload unchanged. The object's
query preservation law alone does not ensure this convention for arbitrary query executions.
Strong eventual consistency uses payload equality. Neither a bottom initial state, monotone
update functions, nor a finite replica type is required.

## Sources

- M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, *Conflict-free replicated data types*, SSS 2011, LNCS 6976; [INRIA RR-7687](https://www.lip6.fr/Marc.Shapiro/papers/RR-7687.pdf), Theorem 2.1, with the explicit payload-observation convention above.
