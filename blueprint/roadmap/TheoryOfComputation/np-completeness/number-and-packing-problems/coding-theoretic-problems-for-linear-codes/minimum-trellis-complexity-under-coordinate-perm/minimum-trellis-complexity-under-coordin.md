# MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-complete

The decision problem [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](minimum-trellis-complexity-permutation-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP](minimum-trellis-complexity-permutation-m.md), and [SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](sat-dec-poly-many-one-red-minimum-trelli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Trellis Complexity Permutation Dec](minimum-trellis-complexity-permutation-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP](minimum-trellis-complexity-permutation-m.md)
- [SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](sat-dec-poly-many-one-red-minimum-trelli.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kashyap (2008), Corollary 3.3 and Section 4.
