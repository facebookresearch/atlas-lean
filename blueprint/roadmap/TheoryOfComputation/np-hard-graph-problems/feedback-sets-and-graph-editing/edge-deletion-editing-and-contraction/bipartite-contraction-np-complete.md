# BIPARTITE CONTRACTION is NP-complete

The BIPARTITE CONTRACTION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIPARTITE CONTRACTION belongs to NP](bipartite-contraction-mem-np.md), and [SAT reduces to BIPARTITE CONTRACTION](sat-dec-poly-many-one-red-bipartite-cont.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BIPARTITE CONTRACTION as a decision problem](bipartite-contraction-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIPARTITE CONTRACTION belongs to NP](bipartite-contraction-mem-np.md)
- [SAT reduces to BIPARTITE CONTRACTION](sat-dec-poly-many-one-red-bipartite-cont.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Heggernes, P. van 't Hof, D. Lokshtanov and C. Paul, "Obtaining a bipartite graph by contracting few edges", SIAM Journal on Discrete Mathematics 27(4) (2013), 2143-2156, doi:10.1137/130907392 (arXiv:1102.5441), Sections 1, 2 and 5.
