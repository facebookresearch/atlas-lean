# QUADRATIC CONGRUENCES with a factored modulus is NP-complete

The decision problem [QUADRATIC CONGRUENCES with a factored modulus](quadratic-congruences-factored-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC CONGRUENCES with a factored modulus belongs to NP](quadratic-congruences-factored-mem-np.md), and [SAT reduces to QUADRATIC CONGRUENCES with a factored modulus](sat-dec-poly-many-one-red-quadratic-cong.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Congruences Factored Dec](quadratic-congruences-factored-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC CONGRUENCES with a factored modulus belongs to NP](quadratic-congruences-factored-mem-np.md)
- [SAT reduces to QUADRATIC CONGRUENCES with a factored modulus](sat-dec-poly-many-one-red-quadratic-cong.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN1], comment; Manders and Adleman (1978).
