# MINIMUM SPANNING TREE DELETING K EDGES is NP-complete

The decision problem MINIMUM SPANNING TREE DELETING K EDGES is NP-complete: it belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Frederickson and Solis-Oba (1999); Liang (2001); Crescenzi and Kann, MAXIMUM MINIMUM
SPANNING TREE DELETING K EDGES.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM SPANNING TREE DELETING K EDGES belongs to NP](minimum-spanning-tree-deleting-kedges-me.md), and [SAT reduces to MINIMUM SPANNING TREE DELETING K EDGES](sat-dec-poly-many-one-red-minimum-spanni.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM SPANNING TREE DELETING K EDGES](minimum-spanning-tree-deleting-kedges-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM SPANNING TREE DELETING K EDGES belongs to NP](minimum-spanning-tree-deleting-kedges-me.md)
- [SAT reduces to MINIMUM SPANNING TREE DELETING K EDGES](sat-dec-poly-many-one-red-minimum-spanni.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
