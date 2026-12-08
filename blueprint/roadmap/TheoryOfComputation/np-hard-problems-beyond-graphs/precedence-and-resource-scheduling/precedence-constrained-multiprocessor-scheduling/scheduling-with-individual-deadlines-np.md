# SCHEDULING WITH INDIVIDUAL DEADLINES is NP-complete

The decision problem SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP](scheduling-with-individual-deadlines-mem.md), and [SAT reduces to SCHEDULING WITH INDIVIDUAL DEADLINES](sat-dec-poly-many-one-red-scheduling-wit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SCHEDULING WITH INDIVIDUAL DEADLINES as a decision problem](scheduling-with-individual-deadlines-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP](scheduling-with-individual-deadlines-mem.md)
- [SAT reduces to SCHEDULING WITH INDIVIDUAL DEADLINES](sat-dec-poly-many-one-red-scheduling-wit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS11] SCHEDULING WITH INDIVIDUAL DEADLINES.
- P. Brucker, M. R. Garey and D. S. Johnson, "Scheduling equal-length tasks under treelike precedence constraints to minimize maximum lateness", Mathematics of Operations Research 2 (1977), 275-284, doi:10.1287/moor.2.3.275.
