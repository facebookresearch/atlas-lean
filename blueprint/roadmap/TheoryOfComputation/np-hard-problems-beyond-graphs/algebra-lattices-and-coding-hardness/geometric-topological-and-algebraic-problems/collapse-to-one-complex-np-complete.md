# COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX is NP-complete

The decision problem COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP](collapse-to-one-complex-mem-np.md), and [SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX](sat-dec-poly-many-one-red-collapse-to-on.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Collapse To One Complex Dec](collapse-to-one-complex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP](collapse-to-one-complex-mem-np.md)
- [SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX](sat-dec-poly-many-one-red-collapse-to-on.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Malgouyres and A. R. Francés, "Determining whether a simplicial 3-complex collapses to a 1-complex is NP-complete", Discrete Geometry for Computer Imagery (DGCI 2008), Lecture Notes in Computer Science 4992, Springer (2008), 177-188, doi:10.1007/978-3-540-79126-3_17.
- M. Tancer, "Recognition of collapsible complexes is NP-complete", Discrete & Computational Geometry 55 (2016), 21-38, doi:10.1007/s00454-015-9747-1 (definitions, Section 2).
