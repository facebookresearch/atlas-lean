# SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS is NP-complete for every fixed number `n ≥ 5` of divisibilities

For every `n : ℕ` with `5 ≤ n`, the decision problem [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS](simultaneous-divisibility-fixed-ndec.md) at `n` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5` of divisibilities](simultaneous-divisibility-fixed-n-mem-np.md), and [SAT reduces to SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS for every fixed number `n ≥ 5` of divisibilities](sat-dec-poly-many-one-red-simultaneous-d-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Simultaneous Divisibility Fixed NDec](simultaneous-divisibility-fixed-ndec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5` of divisibilities](simultaneous-divisibility-fixed-n-mem-np.md)
- [SAT reduces to SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS for every fixed number `n ≥ 5` of divisibilities](sat-dec-poly-many-one-red-simultaneous-d-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN3]; Lipshitz (1977, 1978).
