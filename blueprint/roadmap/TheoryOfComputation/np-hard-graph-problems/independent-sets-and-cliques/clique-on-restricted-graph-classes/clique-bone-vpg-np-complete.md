# CLIQUE on $B_1-VPG$ graphs is NP-complete

The CLIQUE on B₁-VPG graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on `B₁-VPG` graphs belongs to NP](clique-bone-vpg-mem-np.md), and [SAT reduces to CLIQUE on `B₁-VPG` graphs](sat-dec-poly-many-one-red-clique-bone-vp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE on B₁-VPG graphs as a decision problem](clique-bone-vpgdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on `B₁-VPG` graphs belongs to NP](clique-bone-vpg-mem-np.md)
- [SAT reduces to CLIQUE on `B₁-VPG` graphs](sat-dec-poly-many-one-red-clique-bone-vp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Middendorf and F. Pfeiffer, "The max clique problem in classes of string-graphs", Discrete Mathematics 108 (1992), 365-372, doi:10.1016/0012-365X(92)90688-C.
- recorded in S. Felsner, K. Knauer, G. B. Mertzios and T. Ueckerdt, "Intersection graphs of L-shapes and segments in the plane", Discrete Applied Mathematics 206 (2016), doi:10.1016/j.dam.2016.01.028, Section 1.
- A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn and M. Stern, "Vertex intersection graphs of paths on a grid", Journal of Graph Algorithms and Applications 16(2) (2012), 129-150, doi:10.7155/jgaa.00253 (the class $B_1-VPG$).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
