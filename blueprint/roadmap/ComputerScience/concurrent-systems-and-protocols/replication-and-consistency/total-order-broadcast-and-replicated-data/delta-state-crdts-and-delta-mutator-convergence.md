# Delta-state CRDTs and delta-mutator strong eventual consistency

A delta-state CRDT replaces full-state gossip with incremental join-semilattice fragments produced by delta-mutators, preserving state convergence over unreliable networks and matching standard state-based CRDT causal consistency via delta-intervals.

Let $(S, \sqsubseteq, \sqcup, \bot)$ be a join-semilattice with bottom element $\bot$ representing a [monotonic semilattice object](../monotonic-semilattice-objects.md) with inflationary mutators $m : S \to S$ ($X \sqsubseteq m(X)$), and assume every replica $i$ starts at initial state $X_i^0 = \bot$. A *$\delta$-CRDT* $(S, M^\delta, Q)$ is a *delta-state decomposition* of $(S, M, Q)$ if for every mutator $m \in M$ there is a *$\delta$-mutator* $m^\delta \in M^\delta$ satisfying

$$
m(X) = X \sqcup m^\delta(X) \qquad \text{for all } X \in S.
$$

A *$\delta$-group* is inductively either a delta-mutation $m^\delta(X)$ or a join of $\delta$-groups. Each replica $i$ progresses through states $X_i^0 = \bot, X_i^1, X_i^2, \dots$ via transitions $X_i^{k+1} = X_i^k \sqcup d_i^k$, where $d_i^k$ is either a local delta-mutation $m^\delta(X_i^k)$ or a received $\delta$-group. For $0 \le a \le b$, the *$\delta$-interval* $\Delta_i^{a,b}$ is the join of *all* deltas $d_i^k$ (both local delta-mutations and received $\delta$-groups) joined into replica $i$ across steps $a \le k < b$:

$$
\Delta_i^{a,b} = \bigsqcup_{a \le k < b} d_i^k.
$$

**Theorem (Almeida, Shoker, and Baquero).**

1. **Eventual convergence (Proposition 5.1).** If every local delta-mutation generated at every replica is joined (directly or inside a $\delta$-group) at least once into every other replica, then all replicas converge to the identical state, achieving [strong eventual consistency](../strong-eventual-consistency.md) despite message loss, reordering, and duplication.
2. **Causal consistency correspondence (Proposition 6.4 and Corollary 6.5).** If an anti-entropy algorithm ships only $\delta$-intervals and satisfies the *causal delta-merging condition*—joining $\Delta_j^{a,b}$ from replica $j$ into state $X_i$ only when $X_j^a \sqsubseteq X_i$—then every reachable replica state coincides with a reachable state of the corresponding full-state CRDT $(S, M, Q)$ and is causally consistent.

## Proof sketch

For (1), since every replica begins at $\bot$ and every transition is a join with either a local delta-mutation or a join of delta-mutations, associativity, commutativity, and idempotence of $\sqcup$ imply that once all generated delta-mutations have been joined at least once at every replica, every replica holds the exact same least upper bound. For (2), by induction on execution steps, $X_j^b = X_j^a \sqcup \Delta_j^{a,b}$ because $\Delta_j^{a,b}$ includes every local and received delta applied between steps $a$ and $b$. Under the causal delta-merging condition $X_j^a \sqsubseteq X_i$, absorption gives $X_i = X_i \sqcup X_j^a$, and hence

$$
X_i \sqcup \Delta_j^{a,b} = X_i \sqcup X_j^a \sqcup \Delta_j^{a,b} = X_i \sqcup X_j^b,
$$

which simulates a full-state merge with $X_j^b$, while local steps satisfy $X \sqcup m^\delta(X) = m(X)$.

## Depends on

- [Monotonic semilattice objects](../monotonic-semilattice-objects.md)
- [Strong eventual consistency](../strong-eventual-consistency.md)
- [Convergence of state-based CRDTs](../convergence-of-state-based-crdts.md)
- [Causal delivery of updates](../causal-delivery-of-updates.md)

## Proof depends on

- [Monotonic semilattice objects](../monotonic-semilattice-objects.md)
- [Convergence of state-based CRDTs](../convergence-of-state-based-crdts.md)

## Sources

- P. S. Almeida, A. Shoker and C. Baquero, "Delta State Replicated Data Types", *Journal of Parallel and Distributed Computing* 111:162–173, 2018, [doi:10.1016/j.jpdc.2017.08.003](https://doi.org/10.1016/j.jpdc.2017.08.003), Section 4 (Definitions 4.1–4.3), Section 5 (Proposition 5.1 and Algorithm 1), and Section 6 (Definitions 6.1–6.3, Proposition 6.4, Corollary 6.5, and Algorithm 2).
