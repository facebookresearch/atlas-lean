# MAXIMUM K-SATISFIABILITY is NP-complete for every fixed `k ≥ 2`

For every `k : ℕ` with `2 ≤ k`, the decision problem [MAXIMUM K-SATISFIABILITY](maximum-ksatisfiability-dec.md) at `k` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM K-SATISFIABILITY belongs to NP for every fixed `k ≥ 2`](maximum-ksatisfiability-mem-np.md), and [SAT reduces to MAXIMUM K-SATISFIABILITY for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-maximum-ksatis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Maximum KSatisfiability Dec](maximum-ksatisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM K-SATISFIABILITY belongs to NP for every fixed `k ≥ 2`](maximum-ksatisfiability-mem-np.md)
- [SAT reduces to MAXIMUM K-SATISFIABILITY for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-maximum-ksatis.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey, Johnson and Stockmeyer (1976); Garey and Johnson (1979), [LO5]; Crescenzi and Kann, MAXIMUM K-SATISFIABILITY.
