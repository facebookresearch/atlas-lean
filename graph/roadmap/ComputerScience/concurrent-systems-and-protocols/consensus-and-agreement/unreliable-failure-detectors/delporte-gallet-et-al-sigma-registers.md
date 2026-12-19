# Delporte-Gallet–Fauconnier–Guerraoui: $\Sigma$ is the weakest failure detector for registers and $(\Omega, \Sigma)$ for consensus

In asynchronous message passing with crash failures, in every environment and for every nonempty set S of processes, the quorum detector Σ_S is the weakest failure detector to implement a register shared by S, and the pair (Ω_S, Σ_S) is the weakest to implement consensus among S and every type that emulates consensus between two processes.

**Theorem (Delporte-Gallet, Fauconnier and Guerraoui, 2010).** Consider a finite set $\Pi$ of $n$ processes that communicate by message passing through reliable channels and may fail by crashing (halting forever). An *environment* $\mathcal E$ is a set of failure patterns, each with at least one correct process. For a nonempty set $S \subseteq \Pi$, an *$S$-service* is a shared object whose operations may be invoked only by processes of $S$; an implementation of it may use all processes of $\Pi$, each of which runs implementation tasks (processes outside $S$ act as helpers), and must be *robust*: every operation invoked by a correct process of $S$ eventually returns. A failure detector $\mathcal D_1$ is *stronger* than $\mathcal D_2$ in $\mathcal E$ if $\mathcal D_2$ can be implemented in $\mathcal E$ from $\mathcal D_1$ and message passing, and $\mathcal D_1$ is the *weakest* failure detector to implement a service in $\mathcal E$ if the service can be implemented in $\mathcal E$ from $\mathcal D_1$ and message passing and every failure detector from which it can be so implemented is stronger than $\mathcal D_1$.

- The quorum detector $\Sigma_S$ outputs, at each process of $S$ and at each time, a set of processes, such that (intersection) any two sets output at any processes of $S$ and any times intersect, and (completeness) for every correct process $p \in S$, eventually every set output at $p$ contains only correct processes. If no process of $S$ is correct, completeness is vacuous.
- The leader detector $\Omega_S$ outputs, at each process and each time, one process, such that eventually all correct processes of $S$ permanently output the same correct process; this leader belongs to $\Pi$ but need not belong to $S$. $\Omega_S \ast \Sigma_S$ outputs both.

Then, in every environment and for every nonempty $S \subseteq \Pi$:

1. $\Sigma_S$ is the weakest failure detector to implement an atomic register that every process of $S$ can read and write (Proposition 8);
2. $\Omega_S \ast \Sigma_S$ is the weakest failure detector to implement a consensus object shared by the processes of $S$ (Proposition 16);
3. for every $k$ with $2 \le k \le n$, $\Omega \ast \Sigma$ (that is, $S = \Pi$) is the weakest failure detector to implement any object type shared by all processes that emulates consensus among $k$ processes (Propositions 27 and 28).

For $S = \Pi$, items 1 and 2 say that $\Sigma$ is the weakest failure detector for registers (Corollary 15) and $\Omega \ast \Sigma$ for consensus (Corollary 25).

## Expansion

Sufficiency for registers adapts the classical message-passing register emulation of Attiya, Bar-Noy and Dolev, which relies on a majority of correct processes: intersection of the outputs of $\Sigma_S$ replaces intersection of majorities, and completeness ensures that operations of correct processes of $S$ terminate. Necessity is the extraction algorithm of Section 4.3, which uses the register implementation as an open algorithm: every process of $S$ repeatedly writes to a single-writer register built from the implementation, and for each write it records the set of processes that send implementation messages causally after the invocation and before the return of that write; the source proves that these participant sets, collected as in its Figure 1, are pairwise intersecting because a later read must hear from a process that took part in the preceding write, and that eventually they contain only correct processes because writes keep terminating. Quorums are taken from these participant sets themselves; intersecting quorums of the whole system with $S$ would not preserve intersection. For consensus, $\Omega_S$ is extracted from a consensus implementation by the Chandra–Hadzilacos–Toueg technique, $\Sigma_S$ by building an $S$-register from consensus through state machine replication and applying item 1, and a consensus algorithm is given that uses $\Omega_S \ast \Sigma_S$. Item 3 uses Corollary 7, which shows that $\Sigma$ is equivalent to the composition of the detectors $\Sigma_{\{p, q\}}$ over all pairs, and the universality of consensus.

Key unstated prerequisites needed before this node is ready for formalization:

- Failure detectors as oracles, environments, robust implementations of $S$-services with helper processes, and the stronger-than and weakest relations.
- The detectors $\Sigma_S$ and $\Omega_S$ with their exact intersection, completeness and eventual-leader properties.
- The Attiya–Bar-Noy–Dolev register emulation with quorums replacing majorities.
- Extraction of intersecting participant sets from an open register implementation via causal precedence.
- The Chandra–Hadzilacos–Toueg extraction of $\Omega$ and the universality of consensus.

## Depends on

- [Failure detector classes](../failure-detector-classes.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)

## Proof depends on

- [Failure detector classes](../failure-detector-classes.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Chandra–Hadzilacos–Toueg: every failure detector that solves consensus can emulate the eventual leader $\Omega$](chandra-hadzilacos-toueg-weakest-detector.md)
- [Herlihy's wait-free universal construction with helping](../../shared-memory-objects/shared-memory-synchronization/herlihy-wait-free-universal-construction.md)

## Sources

- Carole Delporte-Gallet, Hugues Fauconnier and Rachid Guerraoui, "Tight failure detection bounds on atomic object implementations", *Journal of the ACM* 57(4), 2010, Article 21 (32 pages), [https://doi.org/10.1145/1734213.1734216](https://doi.org/10.1145/1734213.1734216) (Section 2 for the model and the notion of weakest failure detector; Section 3 for $\Sigma_S$ and $\Omega_S$; Proposition 8 and Corollary 15 for registers; Proposition 16 and Corollary 25 for consensus; Corollary 26 and Proposition 27 for types that emulate $2$-consensus).
