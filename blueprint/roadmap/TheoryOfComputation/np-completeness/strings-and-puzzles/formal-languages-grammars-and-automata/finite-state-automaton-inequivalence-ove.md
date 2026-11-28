# FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet is NP-complete

The decision problem [FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet](automaton-inequivalence-unary-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet belongs to NP](automaton-inequivalence-unary-mem-np.md), and [SAT reduces to FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet](sat-dec-poly-many-one-red-automaton-ineq-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Automaton Inequivalence Unary Dec](automaton-inequivalence-unary-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet belongs to NP](automaton-inequivalence-unary-mem-np.md)
- [SAT reduces to FINITE STATE AUTOMATON INEQUIVALENCE over a one-letter alphabet](sat-dec-poly-many-one-red-automaton-ineq-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL1], comment.
