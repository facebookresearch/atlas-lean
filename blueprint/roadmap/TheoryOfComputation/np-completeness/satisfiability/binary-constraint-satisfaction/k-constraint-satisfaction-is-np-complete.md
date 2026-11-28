# K-CONSTRAINT SATISFACTION is NP-complete for every constant `k ≥ 2`

For every `k : ℕ` with `2 ≤ k`, the decision problem [K-CONSTRAINT SATISFACTION](k-constraint-satisfaction-dec.md) at `k` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-CONSTRAINT SATISFACTION belongs to NP for every constant `k ≥ 2`](k-constraint-satisfaction-mem-np.md), and [SAT reduces to K-CONSTRAINT SATISFACTION for every constant `k ≥ 2`](sat-dec-poly-many-one-red-k-constraint-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K Constraint Satisfaction Dec](k-constraint-satisfaction-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-CONSTRAINT SATISFACTION belongs to NP for every constant `k ≥ 2`](k-constraint-satisfaction-mem-np.md)
- [SAT reduces to K-CONSTRAINT SATISFACTION for every constant `k ≥ 2`](sat-dec-poly-many-one-red-k-constraint-s.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM K-CONSTRAINT SATISFACTION; Garey, Johnson and Stockmeyer (1976).
