# FEEDBACK VERTEX SET on edge digraphs is NP-complete

The decision problem FEEDBACK VERTEX SET on edge digraphs belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on edge digraphs belongs to NP](feedback-vertex-set-edge-digraph-mem-np.md), and [SAT reduces to FEEDBACK VERTEX SET on edge digraphs](sat-dec-poly-many-one-red-feedback-verte-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET on edge digraphs as a decision problem](feedback-vertex-set-edge-digraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on edge digraphs belongs to NP](feedback-vertex-set-edge-digraph-mem-np.md)
- [SAT reduces to FEEDBACK VERTEX SET on edge digraphs](sat-dec-poly-many-one-red-feedback-verte-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET, comment on p. 192 ("for edge digraphs [Gavril, 1977a]").
- F. Gavril, "Some NP-complete problems on graphs", Proc. 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore, MD (1977), 91-95.
- F. Harary and R. Z. Norman, "Some properties of line digraphs", Rendiconti del Circolo Matematico di Palermo 9 (1960), 161-168, doi:10.1007/BF02854581 (edge digraphs).
