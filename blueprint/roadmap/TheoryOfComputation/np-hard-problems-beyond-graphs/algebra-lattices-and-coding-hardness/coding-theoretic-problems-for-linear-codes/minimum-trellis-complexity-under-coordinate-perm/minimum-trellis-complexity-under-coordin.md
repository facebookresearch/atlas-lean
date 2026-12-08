# MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-complete

The decision problem [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](minimum-trellis-complexity-permutation-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP](minimum-trellis-complexity-permutation-m.md), and [SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](sat-dec-poly-many-one-red-minimum-trelli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Trellis Complexity Permutation Dec](minimum-trellis-complexity-permutation-d.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP](minimum-trellis-complexity-permutation-m.md)
- [SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](sat-dec-poly-many-one-red-minimum-trelli.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Kashyap, "Matroid pathwidth and code trellis complexity", SIAM Journal on Discrete Mathematics 22 (2008), 256-272, doi:10.1137/070691152 (Corollary 3.3 and Section 4; the problem is "Trellis State-Complexity" of Vardy and "Maximum Partition Rank Permutation" of G. B. Horn and F. R. Kschischang, IEEE Transactions on Information Theory 42 (1996), 2042-2048, doi:10.1109/18.556701, who conjectured it NP-hard).
