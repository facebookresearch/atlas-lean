# SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT LENGTHS, WEIGHTED COMPLETION TIME is NP-complete

The decision problem SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT LENGTHS, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP when all task lengths are `1`](precedence-weighted-completion-unit-leng-2-2.md), and [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME when all task lengths are `1`](sat-dec-poly-many-one-red-precedence-wei.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT LENGTHS, WEIGHTED COMPLETION TIME as a decision problem](precedence-weighted-completion-unit-leng.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP when all task lengths are `1`](precedence-weighted-completion-unit-leng-2-2.md)
- [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME when all task lengths are `1`](sat-dec-poly-many-one-red-precedence-wei.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 237, problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME, comment: "NP-complete in the strong sense and remains so even if all task lengths are 1".
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
