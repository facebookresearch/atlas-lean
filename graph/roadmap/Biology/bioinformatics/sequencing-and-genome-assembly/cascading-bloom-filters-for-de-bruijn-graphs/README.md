# Cascading Bloom filters for de Bruijn graphs

- [Hash functions of a cascade of Bloom filters](cascade-hashes.md)

## Cascade

- [Critical false positives](critical-false-positives.md)
- [Sets of a cascading Bloom filter](cascade-set.md)
- [Filters of a cascading Bloom filter](cascade-filter.md)
- [Querying a truncated cascade from a given filter](query-from.md)
- [Querying a cascade truncated after `t` filters](query.md)
- [The cascade sets decrease every two steps](cascade-set-add-two-subset.md)
- [Even cascade sets consist of nodes](cascade-set-two-mul-subset.md)
- [Odd cascade sets consist of critical false positives](cascade-set-two-mul-add-one-subset.md)
- [Nodes are no critical false positives](disjoint-cascade-set-zero-one.md)
- [Membership in a cascade set decides membership in the node set](mem-iff-even-of-mem-cascade-set.md)
- [Consecutive cascade sets are disjoint](disjoint-cascade-set-succ.md)
- [A rejected word is not in the stored set](not-mem-cascade-set-of-may-contain-eq-fa.md)
- [A queried word that passes the first filters lies in two consecutive sets](mem-cascade-set-or-mem-cascade-set.md)
- [Membership of a queried word that passes the first filters](mem-iff-odd-of-not-mem-cascade-set.md)
- [Correctness of the cascading Bloom filter (Lemma 1)](mem-iff-odd-of-first-reject.md)
- [Correctness of the truncated cascade](query-eq-decide.md)

## De Bruijn

- [Right extensions of a word](right-extensions.md)
- [Left extensions of a word](left-extensions.md)
- [Potential neighbours of a de Bruijn graph node](potential-neighbors.md)
- [A node has at most `2 |Σ|` potential neighbours](card-potential-neighbors-le.md)
- [Right extensions are the out-neighbour candidates](mem-right-extensions-iff.md)
- [Left extensions are the in-neighbour candidates](mem-left-extensions-iff.md)
- [The truncated cascade gives the out-neighbours of a node](de-bruijn-adj-iff-query-right.md)
- [The truncated cascade gives the in-neighbours of a node](de-bruijn-adj-iff-query-left.md)

## Memory

- [Base of the optimal Bloom filter false-positive rate](fp-base.md)
- [Estimated sizes of the cascade sets](estimated-size.md)
- [Estimated bits of a cascade filter](filter-bits.md)
- [The false-positive base as an exponential](fp-base-eq-exp.md)
- [The false-positive rate is below one](fp-base-rpow-lt-one.md)
- [The optimal false-positive rate is `c ^ r`](exp-approx-at-optimum-eq-fp-base-rpow.md)
- [Numerical value of the false-positive base](fp-base-mem-ioo.md)
- [Terms of the memory series of a uniform cascade](filter-bits-const.md)
- [Memory of a cascade with a different first filter (Eq. (4))](has-sum-filter-bits-two.md)
- [Memory of a uniform cascade (Eq. (3))](has-sum-filter-bits-const.md)
