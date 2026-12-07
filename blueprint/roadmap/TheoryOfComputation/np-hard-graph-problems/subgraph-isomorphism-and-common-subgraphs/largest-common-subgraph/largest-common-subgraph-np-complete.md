# LARGEST COMMON SUBGRAPH is NP-complete

The decision problem LARGEST COMMON SUBGRAPH is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT49].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LARGEST COMMON SUBGRAPH belongs to NP](largest-common-subgraph-mem-np.md), and [CLIQUE reduces to LARGEST COMMON SUBGRAPH](clique-dec-poly-many-one-red-largest-com.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem LARGEST COMMON SUBGRAPH](largest-common-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LARGEST COMMON SUBGRAPH belongs to NP](largest-common-subgraph-mem-np.md)
- [CLIQUE reduces to LARGEST COMMON SUBGRAPH](clique-dec-poly-many-one-red-largest-com.md)
- [CLIQUE is NP-complete](../../independent-sets-and-cliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
