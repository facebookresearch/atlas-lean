# INDEPENDENT SET ON BANNER-FREE GRAPHS is NP-complete

The decision problem INDEPENDENT SET ON BANNER-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on `P`-free (banner-free) graphs belongs to NP](independent-set-banner-free-mem-np.md), and [INDEPENDENT SET reduces to INDEPENDENT SET on `P`-free (banner-free) graphs](ind-set-dec-poly-many-one-red-independen.md), a reduction in the direction from INDEPENDENT SET to this problem. Since INDEPENDENT SET is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET ON BANNER-FREE GRAPHS as a decision problem](independent-set-banner-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on `P`-free (banner-free) graphs belongs to NP](independent-set-banner-free-mem-np.md)
- [INDEPENDENT SET reduces to INDEPENDENT SET on `P`-free (banner-free) graphs](ind-set-dec-poly-many-one-red-independen.md)
- [INDEPENDENT-SET is NP-complete](../clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 195, problem [GT20] INDEPENDENT SET, comment: remains NP-complete "for graphs containing no triangles [Poljak, 1974]".
- S. Poljak, "A note on stable sets and colorings of graphs", Commentationes Mathematicae Universitatis Carolinae 15 (1974), 307-309.
- V. E. Alekseev, "On the local restrictions effect on the complexity of finding the graph independence number", in *Combinatorial-algebraic methods in applied mathematics*, Gorkiy University Press (1983), 3-13 (in Russian; as cited by ISGCI).
- T. Abrishami, M. Chudnovsky, C. Dibek and P. Rzążewski, "Polynomial-time algorithm for Maximum Independent Set in bounded-degree graphs with no long induced claws", arXiv:2107.05434 (2021), Introduction: "Already in the early 1980s Alekseev observed that if H is connected, then the Max Weight Independent Set problem (MWIS) remains NP-hard in H-free graphs, unless H is a path or a subdivided claw".
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_814` (P-free), problem Independent set: NP-complete (Alekseev 1983; V. E. Alekseev and V. V. Lozin, "Augmenting graphs for independent sets", Discrete Applied Mathematics 145(1) (2004), 3-10, doi:10.1016/j.dam.2003.09.003); small graph `P` (= 4-pan = banner) as defined at https://www.graphclasses.org/smallgraphs.html.
