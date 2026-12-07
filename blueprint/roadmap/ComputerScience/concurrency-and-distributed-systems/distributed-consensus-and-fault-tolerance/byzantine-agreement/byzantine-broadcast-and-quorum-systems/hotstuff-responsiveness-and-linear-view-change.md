# Liveness, optimistic responsiveness, and linear view change of HotStuff

After global stabilization time in partial synchrony, once all correct replicas remain synchronized in a view with a correct leader for a bounded duration, Basic HotStuff reaches a decision using $O(n)$ authenticators per view without waiting for the worst-case delay bound.

Consider [Basic HotStuff](hotstuff-quorum-certificates-and-locking-model.md) over $n = 3f + 1$ replicas ($f \ge 1$) with at most $f$ Byzantine faults under [partial synchrony](../../distributed-execution-models/part-01/partial-synchrony.md) with unknown stabilization time $\mathrm{GST}$ and post-$\mathrm{GST}$ message delay bound $\Delta$.

1. **Lock witness property (Lemma 3).** If any correct replica is locked on a `pre-commit` certificate `lockedQC`, then at least $f + 1$ correct replicas have voted for a matching `prepareQC` (same node and view).
2. **Post-GST view liveness (Theorem 4).** After $\mathrm{GST}$, there exists a bounded duration $T_f$ such that if all correct replicas remain in view $v$ during $T_f$ and $\mathrm{leader}(v)$ is correct, then all correct replicas reach a decision in view $v$. Moreover, because the leader progresses across the `new-view`, `prepare`, `pre-commit`, and `commit` phases solely upon receiving $n - f = 2f + 1$ messages without waiting for any timeout of duration $\Delta$, the protocol is optimistically responsive.
3. **Linear authenticator complexity.** Using an $(n - f)$-of-$n$ threshold signature scheme so that each quorum certificate is represented by one combined signature, every phase of a view (including view change via `new-view` messages) transmits $O(n)$ authenticators in total across all replicas, giving $O(n)$ authenticators per view.

## Proof sketch

For (1), forming `precommitQC` requires $n - f = 2f + 1$ `pre-commit` votes, at least $f + 1$ of which come from correct replicas that updated their `prepareQC` to the matching certificate before voting `pre-commit`. For (2), let $\mathrm{qc}^*$ be the highest `lockedQC` held by any correct replica at the start of view $v$. The correct leader waits for $n - f = 2f + 1$ `new-view` messages; by [cardinality conditions for threshold Byzantine quorum systems](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md), this set intersects the $f + 1$ correct witnesses from (1) in at least one correct replica, so the leader's `highQC` has view number at least $\mathrm{view}(\mathrm{qc}^*)$. Every correct replica's `safeNode` check therefore succeeds (either extending its lock or carrying a strictly higher `prepareQC` view), allowing all four star-topology leader–replica rounds to complete within bounded time $T_f$ after $\mathrm{GST}$. For (3), each of the four constant-many phases has the leader broadcast one message carrying one threshold signature ($n$ copies) and receive one partial signature per replica ($O(n)$ authenticators).

## Depends on

- [Basic HotStuff quorum certificates, phases, and safeNode predicate](hotstuff-quorum-certificates-and-locking-model.md)
- [Partial synchrony](../../distributed-execution-models/part-01/partial-synchrony.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Proof depends on

- [Basic HotStuff quorum certificates, phases, and safeNode predicate](hotstuff-quorum-certificates-and-locking-model.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)
- [Safety of Basic HotStuff](safety-of-basic-hotstuff.md)

## Sources

- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta and I. Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness", *Proceedings of the 2019 ACM Symposium on Principles of Distributed Computing (PODC '19)*, 2019, pp. 347–356, [doi:10.1145/3293611.3331591](https://doi.org/10.1145/3293611.3331591), Section 4.4 (Lemma 3, Theorem 4, and Complexity analysis).
