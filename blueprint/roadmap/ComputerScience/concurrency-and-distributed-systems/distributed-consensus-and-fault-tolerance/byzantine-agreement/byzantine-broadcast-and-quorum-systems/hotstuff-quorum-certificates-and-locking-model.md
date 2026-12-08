# Basic HotStuff quorum certificates, phases, and safeNode predicate

Basic HotStuff is a view-based Byzantine fault-tolerant state-machine replication protocol for $n = 3f + 1$ replicas under partial synchrony that organizes proposals into a tree of nodes certified by threshold-signature quorum certificates.

Let $n = 3f + 1$ with $f \ge 1$ and at most $f$ Byzantine replicas, equipped with an unforgeable $(n - f)$-of-$n$ threshold signature scheme where $q = n - f = 2f + 1$.

**Tree of nodes and conflict.** Each proposed tree node $b$ carries a client command `b.cmd` and a parent link `b.parent` forming a rooted tree from a genesis root. Two nodes *conflict* if neither is an ancestor of the other in the parent tree.

**Quorum certificate (QC).** A quorum certificate `qc` over a tuple $(\mathrm{type}, v, b)$, with phase $\mathrm{type}$ in `prepare`, `pre-commit`, or `commit` and view number $v \ge 1$, combines $n - f = 2f + 1$ distinct partial signatures from replicas voting for $(\mathrm{type}, v, b)$; it is *valid* if its threshold signature verifies. In Basic HotStuff (Algorithm 1), proposals and phase messages carry a justifying quorum certificate field `m.justify`.

**Replica state and `safeNode`.** Each replica maintains its current view `curView`, its highest seen prepare certificate `prepareQC`, and its lock `lockedQC` (the highest `pre-commit` QC on which it voted `commit`). In the `prepare` phase of a view, a replica votes for a proposal $b$ justified by `qc` only if $b$ extends `qc.node` and the predicate

$$
\mathrm{safeNode}(b, \mathrm{qc}) \iff (b \text{ extends } \mathrm{lockedQC.node}) \lor (\mathrm{qc.viewNumber} > \mathrm{lockedQC.viewNumber})
$$

holds. The first disjunct is the safety rule and the second disjunct is the liveness rule.

**Four phases per view.** In each view $v$ with designated leader $\mathrm{leader}(v)$, replicas run `prepare` (leader collects $n - f$ `new-view` messages, selects the highest `prepareQC` as `highQC`, proposes a child extending `highQC.node`), `pre-commit` (leader forms `prepareQC`), `commit` (leader forms `precommitQC`, replicas update `lockedQC`), and `decide` (leader forms `commitQC`, replicas commit and execute `commitQC.node`).

## Depends on

- [Partial synchrony](../../distributed-execution-models/part-01/partial-synchrony.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Proof depends on

- [Partial synchrony](../../distributed-execution-models/part-01/partial-synchrony.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Sources

- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta and I. Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness", *Proceedings of the 2019 ACM Symposium on Principles of Distributed Computing (PODC '19)*, 2019, pp. 347–356, [doi:10.1145/3293611.3331591](https://doi.org/10.1145/3293611.3331591), Sections 4.1–4.3, Algorithms 1 and 2.
