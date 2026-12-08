# INDEPENDENT SET ON PLANAR 2-SUBDIVISIONS is NP-complete

The decision problem INDEPENDENT SET ON PLANAR 2-SUBDIVISIONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on 2-subdivision ∩ planar graphs belongs to NP](independent-set-two-subdivision-planar-m.md), and [SAT reduces to INDEPENDENT SET on 2-subdivision ∩ planar graphs](sat-dec-poly-many-one-red-independent-se-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET ON PLANAR 2-SUBDIVISIONS as a decision problem](independent-set-two-subdivision-planar-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on 2-subdivision ∩ planar graphs belongs to NP](independent-set-two-subdivision-planar-m.md)
- [SAT reduces to INDEPENDENT SET on 2-subdivision ∩ planar graphs](sat-dec-poly-many-one-red-independent-se-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Poljak, "A note on stable sets and colorings of graphs", Commentationes Mathematicae Universitatis Carolinae 15 (1974), 307-309.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 195, problem [GT20] INDEPENDENT SET, comment: "Remains NP-complete for cubic planar graphs".
- ISGCI, *Information System on Graph Classes and their Inclusions*, class 2-subdivision ∩ planar (gc_675, https://www.graphclasses.org/classes/gc_675.html), problem Independent set: NP-complete, from Poljak.
