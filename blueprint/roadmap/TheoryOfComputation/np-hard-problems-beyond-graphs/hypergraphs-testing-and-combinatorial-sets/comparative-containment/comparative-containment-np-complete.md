# COMPARATIVE CONTAINMENT is NP-complete

The COMPARATIVE CONTAINMENT decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARATIVE CONTAINMENT belongs to NP](comparative-containment-mem-np.md), and [SAT reduces to COMPARATIVE CONTAINMENT](sat-dec-poly-many-one-red-comparative-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMPARATIVE CONTAINMENT as a decision problem](comparative-containment-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARATIVE CONTAINMENT belongs to NP](comparative-containment-mem-np.md)
- [SAT reduces to COMPARATIVE CONTAINMENT](sat-dec-poly-many-one-red-comparative-co.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP10] COMPARATIVE CONTAINMENT, p. 223 ("Reference: [Plaisted, 1976]. Transformation from VERTEX COVER.").
- D. A. Plaisted, "Some polynomial and integer divisibility problems are NP-hard", Proc. 17th Annual Symposium on Foundations of Computer Science (FOCS 1976), 264-267, doi:10.1109/SFCS.1976.29.
