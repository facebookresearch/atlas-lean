# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW remains NP-complete when every capacity is `1`

The decision problem [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW remains NP-complete when every capacity is `1`](unit-capacity-dec-2.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP when every capacity is `1`](undirected-two-commodity-integral-flow-u.md), and [SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW when every capacity is `1`](sat-dec-poly-many-one-red-undirected-two.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unit Capacity Dec](unit-capacity-dec-2.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP when every capacity is `1`](undirected-two-commodity-integral-flow-u.md)
- [SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW when every capacity is `1`](sat-dec-poly-many-one-red-undirected-two.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 217, problem [ND39] UNDIRECTED TWO-COMMODITY INTEGRAL FLOW, comment: "Remains NP-complete even if `c(e) = 1` for all `e ∈ E`".
- S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (the reference Garey and Johnson give for [ND39]).
