# Safety of Basic HotStuff

In Basic HotStuff with $n = 3f + 1$ replicas, at most $f$ Byzantine faults, and unforgeable threshold signatures of quorum size $2f + 1$, no two conflicting nodes can both be committed by correct replicas, even under arbitrary asynchrony.

Consider any execution of [Basic HotStuff](hotstuff-quorum-certificates-and-locking-model.md) over $n = 3f + 1$ replicas ($f \ge 1$) with at most $f$ Byzantine replicas and quorum size $q = 2f + 1$.

1. **Per-view QC uniqueness (Lemma 1).** For any two valid quorum certificates $\mathrm{qc}_1, \mathrm{qc}_2$ of the same phase type ($\mathrm{qc}_1.\mathrm{type} = \mathrm{qc}_2.\mathrm{type}$) whose nodes conflict, their view numbers must differ: $\mathrm{view}(\mathrm{qc}_1) \ne \mathrm{view}(\mathrm{qc}_2)$.
2. **Agreement / Safety (Theorem 2).** If two tree nodes $w$ and $b$ conflict, then no execution can have both a valid `commit` QC for $w$ and a valid `commit` QC for $b$; consequently, no two correct replicas commit conflicting nodes.

## Proof sketch

For (1), if $\mathrm{qc}_1$ and $\mathrm{qc}_2$ had the same type and view $v$, each requires $2f + 1$ votes, so by [cardinality conditions for threshold Byzantine quorum systems](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md) their voter sets intersect in at least $f + 1$ replicas, at least one of which is correct, contradicting that a correct replica casts at most one vote per phase per view.

For (2), suppose for contradiction that valid `commit` QCs $\mathrm{qc}_1$ for $w$ (in view $v_1$) and $\mathrm{qc}_2$ for $b$ (in view $v_2$) both exist. By (1), $v_1 \ne v_2$; assume $v_1 < v_2$. Let $v_s$ be the least view strictly greater than $v_1$ in which a valid `prepare` QC $\mathrm{qc}_s$ exists for some node conflicting with $w$ (such a view exists because $v_2$ has one). By quorum intersection on the $2f + 1$ voters of $\mathrm{qc}_1$ and the $2f + 1$ voters of $\mathrm{qc}_s$, at least one correct replica $r$ voted in both. In view $v_1$, replica $r$ set `lockedQC` to a `pre-commit` QC on $w$ at view $v_1$ before casting its `commit` vote; by minimality of $v_s$, replica $r$ never locked a conflicting node in any view between $v_1$ and $v_s$. Thus when evaluating `safeNode` in view $v_s$, neither disjunct holds: $\mathrm{qc}_s.\mathrm{node}$ conflicts with $w$, and its justifying `prepare` QC cannot have view $> v_1$ without contradicting the minimality of $v_s$. Hence $r$ cannot vote for $\mathrm{qc}_s$, a contradiction.

## Depends on

- [Basic HotStuff quorum certificates, phases, and safeNode predicate](hotstuff-quorum-certificates-and-locking-model.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Proof depends on

- [Basic HotStuff quorum certificates, phases, and safeNode predicate](hotstuff-quorum-certificates-and-locking-model.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Sources

- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta and I. Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness", *Proceedings of the 2019 ACM Symposium on Principles of Distributed Computing (PODC '19)*, 2019, pp. 347–356, [doi:10.1145/3293611.3331591](https://doi.org/10.1145/3293611.3331591), Section 4.4, Lemma 1 and Theorem 2.
