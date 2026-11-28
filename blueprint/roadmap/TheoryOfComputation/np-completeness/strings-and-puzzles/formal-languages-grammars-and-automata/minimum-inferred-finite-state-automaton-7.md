# MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples is NP-complete

For every fixed positive rational `ε = p / q`, with `p` and `q` positive natural numbers, MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples belongs to NP for every fixed rational `ε = p / q > 0`](minimum-inferred-finite-state-automaton-2.md), and [SAT reduces to MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples for every fixed rational `ε = p / q > 0`](sat-dec-poly-many-one-red-minimum-inferr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Inferred Finite State Automaton Nearly Complete Dec](minimum-inferred-finite-state-automaton.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples belongs to NP for every fixed rational `ε = p / q > 0`](minimum-inferred-finite-state-automaton-2.md)
- [SAT reduces to MINIMUM INFERRED FINITE STATE AUTOMATON for nearly complete samples for every fixed rational `ε = p / q > 0`](sat-dec-poly-many-one-red-minimum-inferr.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
