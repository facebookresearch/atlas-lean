# DOMINATING SET is NP-complete

The decision problem DOMINATING SET belongs to NP, and
every decision problem in NP reduces to DOMINATING SET by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET belongs to NP](dominating-set-mem-np.md), and [VERTEX COVER reduces to DOMINATING SET](vertex-cover-dec-poly-many-one-red-domin.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET as a decision problem](dominating-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET belongs to NP](dominating-set-mem-np.md)
- [VERTEX COVER reduces to DOMINATING SET](vertex-cover-dec-poly-many-one-red-domin.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../independent-sets-and-cliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), DOMINATING SET.
