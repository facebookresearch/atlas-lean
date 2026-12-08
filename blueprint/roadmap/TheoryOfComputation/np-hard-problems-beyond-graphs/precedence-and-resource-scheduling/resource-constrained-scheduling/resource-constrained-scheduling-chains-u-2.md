# TWO-PROCESSOR SCHEDULING WITH CHAINS AND ONE UNIT RESOURCE is NP-complete

The decision problem TWO-PROCESSOR SCHEDULING WITH CHAINS AND ONE UNIT RESOURCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource belongs to NP](resource-constrained-scheduling-chains-u-2-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource](sat-dec-poly-many-one-red-resource-const.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR SCHEDULING WITH CHAINS AND ONE UNIT RESOURCE as a decision problem](resource-constrained-scheduling-chains-u.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource belongs to NP](resource-constrained-scheduling-chains-u-2-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource](sat-dec-poly-many-one-red-resource-const.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24, doi:10.1016/0166-218X(83)90012-4, Theorem 7 ("P2|res111, chain, p_j = 1|C_max is NP-hard in the strong sense", by a transformation from 3-PARTITION; read in the Mathematisch Centrum preprint BW 127/80 of the same title).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS10] RESOURCE CONSTRAINED SCHEDULING.
