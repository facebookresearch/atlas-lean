# MAXIMUM CUT ON APEX GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON APEX GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on apex graphs belongs to NP](part-01/simple-max-cut-apex-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on apex graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON APEX GRAPHS as a decision problem](simple-max-cut-apex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on apex graphs belongs to NP](part-01/simple-max-cut-apex-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on apex graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] SIMPLE MAX CUT.
- ISGCI (https://www.graphclasses.org/classes/gc_1181.html), class "apex", problem "Maximum cut" (decision variant): NP-complete, with the references M. Kamiński, "max-cut and containment relations in graphs", WG 2010, Lecture Notes in Computer Science 6410 (2010), 15-26, doi:10.1007/978-3-642-16926-7_4 (journal version: Theoretical Computer Science 438 (2012), 89-95, doi:10.1016/j.tcs.2012.02.036), and F. Barahona, "The max-cut problem on graphs not contractible to K₅", Operations Research Letters 2 (1983), 107-111, doi:10.1016/0167-6377(83)90016-0.
