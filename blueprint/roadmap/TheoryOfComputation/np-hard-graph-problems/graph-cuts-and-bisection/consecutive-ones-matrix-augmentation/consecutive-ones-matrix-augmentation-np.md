# CONSECUTIVE ONES MATRIX AUGMENTATION is NP-complete

The CONSECUTIVE ONES MATRIX AUGMENTATION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP](consecutive-ones-matrix-augmentation-mem.md), and [SAT reduces to CONSECUTIVE ONES MATRIX AUGMENTATION](sat-dec-poly-many-one-red-consecutive-on.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSECUTIVE ONES MATRIX AUGMENTATION as a decision problem](consecutive-ones-matrix-augmentation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP](consecutive-ones-matrix-augmentation-mem.md)
- [SAT reduces to CONSECUTIVE ONES MATRIX AUGMENTATION](sat-dec-poly-many-one-red-consecutive-on.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX AUGMENTATION, p. 229 (references: [Booth, 1975], [Papadimitriou, 1976a]; transformation from OPTIMAL LINEAR ARRANGEMENT).
- K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975).
- W. Lipski, Jr., "Generalizations of the consecutive ones property and related NP-complete problems", Coordinated Science Laboratory Report T-67, University of Illinois at Urbana-Champaign (1978), hdl:2142/74046 (records the result as Booth's, Problem 3).
