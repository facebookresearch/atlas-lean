# COST-PARAMETRIC LINEAR PROGRAMMING is NP-complete for every fixed `q > 0`

For every `q : ℚ` with `0 < q`, the decision problem [COST-PARAMETRIC LINEAR PROGRAMMING](cost-parametric-linear-programming-fixed.md) at `q` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP for every fixed `q > 0`](cost-parametric-linear-programming-fixed-2.md), and [SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING for every fixed `q > 0`](sat-dec-poly-many-one-red-cost-parametri.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Cost Parametric Linear Programming Fixed QDec](cost-parametric-linear-programming-fixed.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP for every fixed `q > 0`](cost-parametric-linear-programming-fixed-2.md)
- [SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING for every fixed `q > 0`](sat-dec-poly-many-one-red-cost-parametri.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP3], comment; Jeroslow (1976).
