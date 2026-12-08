# MINIMUM MAX-FLOW SPANNING TREE is NP-complete

The decision problem MINIMUM MAX-FLOW SPANNING TREE is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Johnson (1985), NP-completeness column 14, problem [1]; Camerini, Galbiati and Maffioli
(1980).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM MAX-FLOW SPANNING TREE belongs to NP](minimum-max-flow-spanning-tree-mem-np.md), and [SAT reduces to MINIMUM MAX-FLOW SPANNING TREE](sat-dec-poly-many-one-red-minimum-max-fl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM MAX-FLOW SPANNING TREE](minimum-max-flow-spanning-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM MAX-FLOW SPANNING TREE belongs to NP](minimum-max-flow-spanning-tree-mem-np.md)
- [SAT reduces to MINIMUM MAX-FLOW SPANNING TREE](sat-dec-poly-many-one-red-minimum-max-fl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
