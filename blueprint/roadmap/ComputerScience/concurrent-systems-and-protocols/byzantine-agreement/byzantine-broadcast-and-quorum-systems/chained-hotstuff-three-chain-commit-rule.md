# Three-chain commit rule and safety of Chained HotStuff

Chained HotStuff pipelines the three voting phases of Basic HotStuff across consecutive views using a single generic vote message, committing a block safely once a direct three-chain of consecutive-view quorum certificates extends it.

In *Chained HotStuff* over $n = 3f + 1$ replicas ($f \ge 1$) with at most $f$ Byzantine faults and quorum size $q = 2f + 1$, every view executes one generic voting phase whose $2f + 1$ votes form a `genericQC` passed to the next view's leader, with blank dummy nodes padding skipped views so that height equals view number. For a node $b^*$, write $b'' = b^*.\mathrm{justify.node}$, $b' = b''.\mathrm{justify.node}$, and $b = b'.\mathrm{justify.node}$.

- $b^*$ forms a *one-chain* if $b'' = b^*.\mathrm{parent}$ (updating `genericQC` to $b^*.\mathrm{justify}$).
- $b^*$ forms a *two-chain* if $b^*$ forms a one-chain and $b' = b''.\mathrm{parent}$ (updating `lockedQC` to $b''.\mathrm{justify}$).
- $b^*$ forms a *three-chain* if $b''$ forms a two-chain and $b^*$ forms a one-chain (i.e., $b^*.\mathrm{parent} = b''$, $b''.\mathrm{parent} = b'$, and $b'.\mathrm{parent} = b$, with direct QC justifications at every link).

**Theorem (Three-chain safety — Yin et al., full version Appendix A, Theorem 5).** When a correct replica observes a valid node $b^*$ forming a three-chain rooted at $b$, it commits $b$ and its entire ancestor prefix. No two correct replicas ever commit conflicting nodes under this three-chain rule.

## Proof sketch

The three consecutive direct links $b \leftarrow b' \leftarrow b'' \leftarrow b^*$ play the exact roles of the `prepare`, `pre-commit`, and `commit` quorum certificates of [Basic HotStuff](hotstuff-quorum-certificates-and-locking-model.md): the QC inside $b'$ certifies `prepare` for $b$; the QC inside $b''$ (a one-chain from $b'$) certifies `pre-commit` for $b$; and when a correct replica votes for $b^*$ forming a two-chain from $b''$, it updates `lockedQC` to $b''.\mathrm{justify}$ (the QC on $b'$). Any valid QC for a conflicting node at a minimal higher view must share a correct voter with the QC for $b''$ (inside $b^*$), which is blocked by `safeNode` exactly as in [Safety of Basic HotStuff](safety-of-basic-hotstuff.md).

## Depends on

- [Basic HotStuff quorum certificates, phases, and safeNode predicate](hotstuff-quorum-certificates-and-locking-model.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Proof depends on

- [Safety of Basic HotStuff](safety-of-basic-hotstuff.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Sources

- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta and I. Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness", *Proceedings of the 2019 ACM Symposium on Principles of Distributed Computing (PODC '19)*, 2019, pp. 347–356, [doi:10.1145/3293611.3331591](https://doi.org/10.1145/3293611.3331591), Section 5, Algorithm 3 and Figures 1–2.
- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta and I. Abraham, "HotStuff: BFT Consensus in the Lens of Blockchain" (full version of PODC '19), 2019, [https://arxiv.org/abs/1803.05069](https://arxiv.org/abs/1803.05069), Appendix A, Theorem 5.
