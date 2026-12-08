# FEEDBACK VERTEX SET is NP-complete on tournaments

The decision problem FEEDBACK VERTEX SET on tournaments belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET belongs to NP on tournaments](feedback-vertex-set-tournaments-mem-np.md), and [VERTEX COVER reduces to FEEDBACK VERTEX SET on tournaments](vertex-cover-dec-poly-many-one-red-feedb.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET on tournaments as a decision problem](feedback-vertex-set-tournaments-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET belongs to NP on tournaments](feedback-vertex-set-tournaments-mem-np.md)
- [VERTEX COVER reduces to FEEDBACK VERTEX SET on tournaments](vertex-cover-dec-poly-many-one-red-feedb.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../independent-sets-and-cliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET.
- E. Speckenmeyer, "On feedback problems in digraphs", in *Graph-Theoretic Concepts in Computer Science (WG '89)*, Lecture Notes in Computer Science 411, Springer (1990), 218-231, doi:10.1007/3-540-52292-1_16 (reduction from VERTEX COVER to FEEDBACK VERTEX SET in tournaments).
- recorded in M. Mnich, V. Vassilevska Williams and L. A. Végh, "A 7/3-approximation for feedback vertex sets in tournaments", 24th Annual European Symposium on Algorithms (ESA 2016), LIPIcs 57 (2016), 67:1-67:14, doi:10.4230/LIPIcs.ESA.2016.67 (arXiv:1511.01137), Section 1 ("The Feedback Vertex Set problem remains NP-complete and APX-hard in tournaments").
