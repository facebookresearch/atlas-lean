# TWO-MACHINE OPEN SHOP WITH RELEASE DATES, MAKESPAN is NP-complete

The decision problem TWO-MACHINE OPEN SHOP WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP O2|r_i|Cmax belongs to NP](two-machine-open-shop-release-dates-mem.md), and [SAT reduces to OPEN SHOP O2|r_i|Cmax](sat-dec-poly-many-one-red-two-machine-op.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE OPEN SHOP WITH RELEASE DATES, MAKESPAN as a decision problem](two-machine-open-shop-release-dates-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP O2|r_i|Cmax belongs to NP](two-machine-open-shop-release-dates-mem.md)
- [SAT reduces to OPEN SHOP O2|r_i|Cmax](sat-dec-poly-many-one-red-two-machine-op.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Minimizing maximum lateness in a two-machine open shop", Mathematics of Operations Research 6 (1981), 153-158, doi:10.1287/moor.6.1.153; Erratum, Mathematics of Operations Research 7 (1982), 635, doi:10.1287/moor.7.4.635.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Open-shop problems without preemption" (`O2|r_i|C_max`, minimal NP-hard in the strong sense, credited to Lawler, Lenstra, and Rinnooy Kan 1981, 1982).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING (the parent problem).
