# SEQUENCING TO MINIMIZE WEIGHTED TARDINESS is NP-complete

The decision problem SEQUENCING TO MINIMIZE WEIGHTED TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE WEIGHTED TARDINESS belongs to NP](part-03/sequencing-to-minimize-weighted-tardines-5.md), and [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS](part-03/sat-dec-poly-many-one-red-sequencing-to.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE WEIGHTED TARDINESS as a decision problem](sequencing-to-minimize-weighted-tardines-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE WEIGHTED TARDINESS belongs to NP](part-03/sequencing-to-minimize-weighted-tardines-5.md)
- [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS](part-03/sat-dec-poly-many-one-red-sequencing-to.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS.
- E. L. Lawler, "A "pseudopolynomial" algorithm for sequencing jobs to minimize total tardiness", Annals of Discrete Mathematics 1 (1977), 331-342, doi:10.1016/S0167-5060(08)70742-8.
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 4(d).
