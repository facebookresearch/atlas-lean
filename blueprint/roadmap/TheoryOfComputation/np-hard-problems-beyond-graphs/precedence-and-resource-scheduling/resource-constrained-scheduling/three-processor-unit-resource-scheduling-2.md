# THREE-PROCESSOR RESOURCE CONSTRAINED SCHEDULING WITH UNIT BOUNDS is NP-complete

The decision problem THREE-PROCESSOR RESOURCE CONSTRAINED SCHEDULING WITH UNIT BOUNDS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING belongs to NP for three processors and unit resources](three-processor-unit-resource-scheduling-2-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING for three processors and unit resources](sat-dec-poly-many-one-red-three-processo-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR RESOURCE CONSTRAINED SCHEDULING WITH UNIT BOUNDS as a decision problem](three-processor-unit-resource-scheduling.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING belongs to NP for three processors and unit resources](three-processor-unit-resource-scheduling-2-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING for three processors and unit resources](sat-dec-poly-many-one-red-three-processo-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24, doi:10.1016/0166-218X(83)90012-4 (the problem `P3 | res·11, p_j = 1 | C_max`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problems [SS10] RESOURCE CONSTRAINED SCHEDULING (parent problem) and [GT11] PARTITION INTO TRIANGLES (source problem of the reduction below).
