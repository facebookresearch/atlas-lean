# TOURNAMENT FIXING (balanced knockout tournaments) is NP-complete

The decision problem [TOURNAMENT FIXING (balanced knockout tournaments)](balanced-knockout-tournament-fixing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP](balanced-knockout-tournament-fixing-mem.md), and [SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments)](sat-dec-poly-many-one-red-balanced-knock.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Balanced Knockout Tournament Fixing Dec](balanced-knockout-tournament-fixing-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP](balanced-knockout-tournament-fixing-mem.md)
- [SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments)](sat-dec-poly-many-one-red-balanced-knock.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Aziz, S. Gaspers, S. Mackenzie, N. Mattei, P. Stursberg and T. Walsh, "Fixing a balanced knockout tournament", Proceedings of the Twenty-Eighth AAAI Conference on Artificial Intelligence (AAAI 2014), 552-558, doi:10.1609/aaai.v28i1.8805, Theorem 1.
