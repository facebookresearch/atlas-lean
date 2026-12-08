# MINIMUM LENGTH GENERATOR SEQUENCE is NP-complete

The decision problem MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP](minimum-length-generator-sequence-mem-np.md), and [SAT reduces to MINIMUM LENGTH GENERATOR SEQUENCE](sat-dec-poly-many-one-red-minimum-length.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM LENGTH GENERATOR SEQUENCE as a decision problem](minimum-length-generator-sequence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP](minimum-length-generator-sequence-mem-np.md)
- [SAT reduces to MINIMUM LENGTH GENERATOR SEQUENCE](sat-dec-poly-many-one-red-minimum-length.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [5] MINIMUM LENGTH GENERATOR SEQUENCE.
- S. Even and O. Goldreich, "The minimum-length generator sequence problem is NP-hard", J. Algorithms 2 (1981), 311-313, doi:10.1016/0196-6774(81)90029-8.
