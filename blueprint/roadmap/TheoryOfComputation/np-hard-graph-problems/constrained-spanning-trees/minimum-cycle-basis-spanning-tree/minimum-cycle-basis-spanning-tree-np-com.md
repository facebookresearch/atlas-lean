# MINIMUM CYCLE BASIS SPANNING TREE is NP-complete

The decision problem MINIMUM CYCLE BASIS SPANNING TREE is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Johnson (1985), NP-completeness column 14, problem [2]; Deo, Prabhu and Krishnamoorthy
(1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM CYCLE BASIS SPANNING TREE belongs to NP](minimum-cycle-basis-spanning-tree-mem-np.md), and [SAT reduces to MINIMUM CYCLE BASIS SPANNING TREE](sat-dec-poly-many-one-red-minimum-cycle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM CYCLE BASIS SPANNING TREE](minimum-cycle-basis-spanning-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM CYCLE BASIS SPANNING TREE belongs to NP](minimum-cycle-basis-spanning-tree-mem-np.md)
- [SAT reduces to MINIMUM CYCLE BASIS SPANNING TREE](sat-dec-poly-many-one-red-minimum-cycle.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
