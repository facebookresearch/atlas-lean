# INTEGRAL FLOW WITH HOMOLOGOUS ARCS AND UNIT CAPACITIES is NP-complete

The decision problem INTEGRAL FLOW WITH HOMOLOGOUS ARCS AND UNIT CAPACITIES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities belongs to NP](integral-flow-homologous-arcs-unit-capac-2-2.md), and [SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities](sat-dec-poly-many-one-red-integral-flow-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTEGRAL FLOW WITH HOMOLOGOUS ARCS AND UNIT CAPACITIES as a decision problem](integral-flow-homologous-arcs-unit-capac.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities belongs to NP](integral-flow-homologous-arcs-unit-capac-2-2.md)
- [SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities](sat-dec-poly-many-one-red-integral-flow-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND35] INTEGRAL FLOW WITH HOMOLOGOUS ARCS, p. 215, comment ("Remains NP-complete if c(a) = 1 for all a ∈ A (by modifying the construction in [Even, Itai, and Shamir, 1976])").
- S. Even, A. Itai and A. Shamir, "On the complexity of timetable and multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048.
