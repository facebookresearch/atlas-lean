# TOURNAMENT FIXING (balanced knockout tournaments) is NP-complete

The decision problem [TOURNAMENT FIXING (balanced knockout tournaments)](balanced-knockout-tournament-fixing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP](balanced-knockout-tournament-fixing-mem.md), and [SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments)](sat-dec-poly-many-one-red-balanced-knock.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Balanced Knockout Tournament Fixing Dec](balanced-knockout-tournament-fixing-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP](balanced-knockout-tournament-fixing-mem.md)
- [SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments)](sat-dec-poly-many-one-red-balanced-knock.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Aziz, Gaspers, Mackenzie, Mattei, Stursberg and Walsh (2014), Theorem 1.
