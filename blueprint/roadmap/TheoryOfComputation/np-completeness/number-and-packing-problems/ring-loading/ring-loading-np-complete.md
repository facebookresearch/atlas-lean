# RING LOADING is NP-complete

RING LOADING is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Schrijver, Seymour and Winkler (1998), Sections 2-3; Cosares and Saniee (1994); Crescenzi and Kann, MINIMUM RING LOADING.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RING LOADING belongs to NP](ring-loading-mem-np.md), and [PARTITION reduces to RING LOADING](partition-dec-poly-many-one-red-ring-loa.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RING LOADING as a decision problem](ring-loading-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RING LOADING belongs to NP](ring-loading-mem-np.md)
- [PARTITION reduces to RING LOADING](partition-dec-poly-many-one-red-ring-loa.md)
- [PARTITION is NP-complete](../partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
