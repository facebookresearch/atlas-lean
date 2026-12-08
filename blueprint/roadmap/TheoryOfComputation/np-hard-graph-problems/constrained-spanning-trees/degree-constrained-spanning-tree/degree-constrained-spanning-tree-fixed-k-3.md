# DEGREE CONSTRAINED SPANNING TREE is NP-complete for every fixed $K \ge 2$

For every natural number $K \ge 2$, the DEGREE CONSTRAINED SPANNING TREE for fixed K ≥ 2 decision problem with degree bound $K$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEGREE CONSTRAINED SPANNING TREE belongs to NP for every fixed `K ≥ 2`](degree-constrained-spanning-tree-fixed-k-3-2.md), and [SAT reduces to DEGREE CONSTRAINED SPANNING TREE for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-degree-constra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEGREE CONSTRAINED SPANNING TREE for fixed K ≥ 2 as a decision problem](degree-constrained-spanning-tree-fixed-k-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEGREE CONSTRAINED SPANNING TREE belongs to NP for every fixed `K ≥ 2`](degree-constrained-spanning-tree-fixed-k-3-2.md)
- [SAT reduces to DEGREE CONSTRAINED SPANNING TREE for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-degree-constra.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND1] DEGREE CONSTRAINED SPANNING TREE, p. 206 (comment: "Remains NP-complete for any fixed K ≥ 2").
