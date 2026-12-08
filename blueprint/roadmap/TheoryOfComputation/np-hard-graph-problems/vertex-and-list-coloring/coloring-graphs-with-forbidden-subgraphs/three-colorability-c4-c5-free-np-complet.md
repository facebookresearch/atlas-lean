# 3-COLORABILITY OF (C4, C5)-FREE GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF $(C_4, C_5)$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF (C4,C5)-FREE GRAPHS belongs to NP](three-colorability-c4-c5-free-mem-np.md), and [SAT reduces to 3-COLORABILITY OF (C4,C5)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF (C4, C5)-FREE GRAPHS as a decision problem](three-colorability-c4-c5-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF (C4,C5)-FREE GRAPHS belongs to NP](three-colorability-c4-c5-free-mem-np.md)
- [SAT reduces to 3-COLORABILITY OF (C4,C5)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY, the problem restricted here.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- T. Emden-Weinert, S. Hougardy and B. Kreuter, "Uniquely colourable graphs and the hardness of colouring graphs of large girth", Combinatorics, Probability and Computing 7 (1998), 375-386, doi:10.1017/S0963548398003678.
