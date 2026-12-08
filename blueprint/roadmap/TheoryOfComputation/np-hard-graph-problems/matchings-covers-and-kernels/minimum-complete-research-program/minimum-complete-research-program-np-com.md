# MINIMUM COMPLETE RESEARCH PROGRAM is NP-complete

The decision problem MINIMUM COMPLETE RESEARCH PROGRAM is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Johnson (1983), problem [4]; Lageweg, Lawler, Lenstra and Rinnooy Kan (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP](minimum-complete-research-program-mem-np.md), and [VERTEX COVER reduces to MINIMUM COMPLETE RESEARCH PROGRAM](vertex-cover-dec-poly-many-one-red-minim.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM COMPLETE RESEARCH PROGRAM](minimum-complete-research-program-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP](minimum-complete-research-program-mem-np.md)
- [VERTEX COVER reduces to MINIMUM COMPLETE RESEARCH PROGRAM](vertex-cover-dec-poly-many-one-red-minim.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../independent-sets-and-cliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
