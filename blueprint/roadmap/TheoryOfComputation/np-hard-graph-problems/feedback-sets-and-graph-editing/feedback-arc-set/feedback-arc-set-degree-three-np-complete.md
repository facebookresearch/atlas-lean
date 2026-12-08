# FEEDBACK ARC SET with total degree at most 3 is NP-complete

The decision problem FEEDBACK ARC SET with total degree at most 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK ARC SET with total degree at most 3 belongs to NP](feedback-arc-set-degree-three-mem-np.md), and [SAT reduces to FEEDBACK ARC SET with total degree at most 3](sat-dec-poly-many-one-red-feedback-arc-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK ARC SET with total degree at most 3 as a decision problem](feedback-arc-set-degree-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK ARC SET with total degree at most 3 belongs to NP](feedback-arc-set-degree-three-mem-np.md)
- [SAT reduces to FEEDBACK ARC SET with total degree at most 3](sat-dec-poly-many-one-red-feedback-arc-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT8] FEEDBACK ARC SET, comment on p. 192 ("Remains NP-complete for digraphs in which no vertex has total in-degree and out-degree more than 3, and for edge digraphs [Gavril, 1977a]").
- F. Gavril, "Some NP-complete problems on graphs", Proc. 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore, MD (1977), 91-95.
