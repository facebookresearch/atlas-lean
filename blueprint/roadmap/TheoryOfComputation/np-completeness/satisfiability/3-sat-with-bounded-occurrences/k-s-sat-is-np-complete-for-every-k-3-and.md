# (k,s)-SAT is NP-complete for every `k ≥ 3` and every `s ≥ f(k) + 1`

For every fixed `k ≥ 3` and `s ≥ f(k) + 1`, satisfiability of `(k, s)`-formulas is NP-complete. This includes the case `s = f(k) + 1`.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [(k,s)-SAT belongs to NP for every `k ≥ 3` and every `s ≥ f(k) + 1` in particular at the occurrence threshold `s = f(k) + 1`](k-ssat-occurrence-threshold-mem-np.md), and [SAT reduces to (k,s)-SAT for every `k ≥ 3` and every `s ≥ f(k) + 1` in particular at the occurrence threshold `s = f(k) + 1`](sat-dec-poly-many-one-red-k-ssat-occurre.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K SSat Dec](k-ssat-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [(k,s)-SAT belongs to NP for every `k ≥ 3` and every `s ≥ f(k) + 1` in particular at the occurrence threshold `s = f(k) + 1`](k-ssat-occurrence-threshold-mem-np.md)
- [SAT reduces to (k,s)-SAT for every `k ≥ 3` and every `s ≥ f(k) + 1` in particular at the occurrence threshold `s = f(k) + 1`](sat-dec-poly-many-one-red-k-ssat-occurre.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
