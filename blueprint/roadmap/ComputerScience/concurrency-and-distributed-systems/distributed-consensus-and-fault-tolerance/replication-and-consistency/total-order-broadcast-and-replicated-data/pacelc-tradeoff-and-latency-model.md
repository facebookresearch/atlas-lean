# PACELC trade-off and timed memory-consistency network model

The PACELC formulation extends the CAP partition trade-off to partition-free executions by pairing availability-versus-consistency under partitions with latency-versus-consistency in timed message-passing networks.

Abadi's *PACELC principle* classifies replicated data systems along two orthogonal regimes:

- **Partition regime (`P -> A vs C`).** When a network partition occurs, a replicated read/write service must trade off availability against atomic consistency ([the CAP theorem](../part-03/the-cap-theorem.md)).
- **Normal (else) regime (`E -> L vs C`).** Even when the network operates reliably without partitions or failures, a system must trade off operation response latency against strong consistency (such as [linearizability](../../../shared-memory-concurrency/shared-memory-objects/part-01/linearizability.md) versus [sequential consistency](../../../shared-memory-concurrency/shared-memory-objects/shared-memory-synchronization/sequential-consistency-of-concurrent-histories.md) or weaker eventual models).

To make the normal-regime latency trade-off mathematically precise, Attiya and Welch model a *timed memory-consistency system (MCS)* over a finite set $P$ of processes with local real-time clocks $C_p : \mathbb{R} \to \mathbb{R}$ and reliable point-to-point channels:

- **Bounded delay with uncertainty.** Fixed parameters $d \ge u \ge 0$ constrain every message's real-time delivery delay to the interval $[d - u, d]$, where $d$ is the maximum network delay and $u$ is the delay uncertainty.
- **Imperfect versus perfect clocks.** In the *imperfect-clock model* (Section 3, $u > 0$), each clock advances at real-time rate ($C_p(t) = t + c_p$) with unknown constant offset $c_p$. In the *perfect-clock, known-delay model* (Section 4), clocks are perfectly synchronized ($C_p(t) = t$ for all $p \in P$) and message delays are exact ($u = 0$, every message takes time $d$).
- **Worst-case response times.** For a read/write object $X$, $|\mathrm{Read}(X)|$ and $|\mathrm{Write}(X)|$ denote the supremum over all admissible executions of the real-time elapsed between call and response of a read or write on $X$, and $|\mathrm{Read}|$, $|\mathrm{Write}|$ denote the maxima over all objects.

## Depends on

- [The CAP theorem](../part-03/the-cap-theorem.md)
- [Linearizability](../../../shared-memory-concurrency/shared-memory-objects/part-01/linearizability.md)
- [Sequential consistency of concurrent histories](../../../shared-memory-concurrency/shared-memory-objects/shared-memory-synchronization/sequential-consistency-of-concurrent-histories.md)

## Proof depends on

- [The CAP theorem](../part-03/the-cap-theorem.md)
- [Linearizability](../../../shared-memory-concurrency/shared-memory-objects/part-01/linearizability.md)
- [Sequential consistency of concurrent histories](../../../shared-memory-concurrency/shared-memory-objects/shared-memory-synchronization/sequential-consistency-of-concurrent-histories.md)

## Sources

- D. J. Abadi, "Consistency Tradeoffs in Modern Distributed Database System Design: CAP is Only Part of the Story", *Computer* 45(2):37–42, 2012, [doi:10.1109/MC.2012.33](https://doi.org/10.1109/MC.2012.33), Sections "The PACELC Formulation" and "PACELC Applied".
- H. Attiya and J. L. Welch, "Sequential Consistency versus Linearizability", *ACM Transactions on Computer Systems* 12(2):91–122, 1994, [doi:10.1145/176575.176576](https://doi.org/10.1145/176575.176576), Sections 2.1–2.3 and 4.1.
