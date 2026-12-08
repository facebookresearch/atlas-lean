# 1 × n EDGE-MATCHING PUZZLE is NP-complete

The decision problem 1 × n EDGE-MATCHING PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [1 × n EDGE-MATCHING PUZZLE belongs to NP](one-by-nedge-matching-puzzle-mem-np.md), and [SAT reduces to 1 × n EDGE-MATCHING PUZZLE](sat-dec-poly-many-one-red-one-by-nedge-m.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [1 × n EDGE-MATCHING PUZZLE as a decision problem](one-by-nedge-matching-puzzle-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [1 × n EDGE-MATCHING PUZZLE belongs to NP](one-by-nedge-matching-puzzle-mem-np.md)
- [SAT reduces to 1 × n EDGE-MATCHING PUZZLE](sat-dec-poly-many-one-red-one-by-nedge-m.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, P. Manurangsi, and A. Yodpinyanee, "Even 1 × n edge-matching and jigsaw puzzles are really hard", Journal of Information Processing 25 (2017), 682-694, doi:10.2197/ipsjjip.25.682 (arXiv:1701.00146), Definition 3 ($h \times w$ Edge-Matching Puzzle) and Theorem 1 (gap hardness of 1 × n placement, whose yes side is a complete assembly).
- M. Ebbesen, P. Fischer, and C. Witt, "Edge-matching problems with rotations", in *Fundamentals of Computation Theory (FCT 2011)*, Lecture Notes in Computer Science 6914 (2011), 114-125, doi:10.1007/978-3-642-22953-4_10 (NP-hardness for a $1 \times n$ target, as cited by Bosboom et al.).
