# DIRECTED TWO-COMMODITY INTEGRAL FLOW WITH COMMON TERMINALS is NP-complete

The decision problem DIRECTED TWO-COMMODITY INTEGRAL FLOW WITH COMMON TERMINALS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs belongs to NP](directed-two-commodity-integral-flow-com-4-2.md), and [SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs](sat-dec-poly-many-one-red-directed-two-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED TWO-COMMODITY INTEGRAL FLOW WITH COMMON TERMINALS as a decision problem](directed-two-commodity-integral-flow-com-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs belongs to NP](directed-two-commodity-integral-flow-com-4-2.md)
- [SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs](sat-dec-poly-many-one-red-directed-two-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND38] DIRECTED TWO-COMMODITY INTEGRAL FLOW, p. 216, comment ("Variant in which s₁ = s₂, t₁ = t₂, and arcs can be restricted to carry only one specified commodity is also NP-complete (follows from [Even, Itai, and Shamir, 1976])").
- S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048.
