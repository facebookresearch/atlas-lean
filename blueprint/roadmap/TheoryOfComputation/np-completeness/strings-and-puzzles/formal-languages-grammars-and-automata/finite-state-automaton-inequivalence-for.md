# FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages is NP-complete

The decision problem [FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages](automaton-inequivalence-finite-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages belongs to NP](automaton-inequivalence-finite-mem-np.md), and [SAT reduces to FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages](sat-dec-poly-many-one-red-automaton-ineq.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Automaton Inequivalence Finite Dec](automaton-inequivalence-finite-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages belongs to NP](automaton-inequivalence-finite-mem-np.md)
- [SAT reduces to FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages](sat-dec-poly-many-one-red-automaton-ineq.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL1], comment.
