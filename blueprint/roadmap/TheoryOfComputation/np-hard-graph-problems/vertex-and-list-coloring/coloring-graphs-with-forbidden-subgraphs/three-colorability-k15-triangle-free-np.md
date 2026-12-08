# 3-COLORABILITY OF (K1,5, K3)-FREE GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF $(K_{1,5}, K_3)$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS belongs to NP](three-colorability-k15-triangle-free-mem.md), and [SAT reduces to 3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF (K1,5, K3)-FREE GRAPHS as a decision problem](three-colorability-k15-triangle-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS belongs to NP](three-colorability-k15-triangle-free-mem.md)
- [SAT reduces to 3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- F. Maffray and M. Preissmann, "On the NP-completeness of the k-colorability problem for triangle-free graphs", Discrete Mathematics 162 (1996), 313-317, doi:10.1016/S0012-365X(97)89267-9.
- ISGCI (Information System on Graph Classes and their Inclusions), class $(K_{1,5}, \text{triangle})$-free (gc_921), problem 3-Colourability: NP-complete [Maffray and Preissmann 1996].
