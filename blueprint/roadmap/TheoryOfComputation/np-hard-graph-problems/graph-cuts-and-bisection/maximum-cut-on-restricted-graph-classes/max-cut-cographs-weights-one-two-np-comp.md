# WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 is NP-complete

The decision problem WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAX CUT for cographs with edge weights 1 and 2 belongs to NP](max-cut-cographs-weights-one-two-mem-np.md), and [SAT reduces to MAX CUT for cographs with edge weights 1 and 2](sat-dec-poly-many-one-red-max-cut-cograp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 as a decision problem](max-cut-cographs-weights-one-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAX CUT for cographs with edge weights 1 and 2 belongs to NP](max-cut-cographs-weights-one-two-mem-np.md)
- [SAT reduces to MAX CUT for cographs with edge weights 1 and 2](sat-dec-poly-many-one-red-max-cut-cograp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, p. 210 (the problem).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 8 (1987), 438-448, doi:10.1016/0196-6774(87)90021-6 (records Bodlaender's result: MAX CUT is in P for cographs in the unweighted version, and NP-complete for cographs "if even just weights 1 and 2 are allowed", citing H. L. Bodlaender, "The maximum cut and minimum cut into bounded sets problems of cographs", manuscript, June 1987).
