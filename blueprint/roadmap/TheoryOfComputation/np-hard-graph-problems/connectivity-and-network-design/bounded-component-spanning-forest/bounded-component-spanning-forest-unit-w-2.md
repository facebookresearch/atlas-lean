# BOUNDED COMPONENT SPANNING FOREST with unit weights is NP-complete for every fixed $B \ge 3$

For every natural number $B \ge 3$, the BOUNDED COMPONENT SPANNING FOREST with unit weights decision problem with weight bound $B$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED COMPONENT SPANNING FOREST with unit weights belongs to NP for every fixed `B ≥ 3`](bounded-component-spanning-forest-unit-w-2-2.md), and [SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights for every fixed `B ≥ 3`](sat-dec-poly-many-one-red-bounded-compon.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED COMPONENT SPANNING FOREST with unit weights and a fixed weight bound as a decision problem](bounded-component-spanning-forest-unit-w.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED COMPONENT SPANNING FOREST with unit weights belongs to NP for every fixed `B ≥ 3`](bounded-component-spanning-forest-unit-w-2-2.md)
- [SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights for every fixed `B ≥ 3`](sat-dec-poly-many-one-red-bounded-compon.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND10] BOUNDED COMPONENT SPANNING FOREST, p. 208, comment: "Remains NP-complete even if all weights equal 1 and B is any fixed integer larger than 2 [Garey and Johnson, ——]" (unpublished).
- M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3, Theorem 2.1(a).
