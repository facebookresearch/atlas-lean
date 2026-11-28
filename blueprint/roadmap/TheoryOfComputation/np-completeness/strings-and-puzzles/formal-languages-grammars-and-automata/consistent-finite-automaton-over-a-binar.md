# CONSISTENT FINITE AUTOMATON over a binary alphabet is NP-complete

The decision problem [CONSISTENT FINITE AUTOMATON over a binary alphabet](consistent-finite-automaton-binary-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP](consistent-finite-automaton-binary-mem-n.md), and [SAT reduces to CONSISTENT FINITE AUTOMATON over a binary alphabet](sat-dec-poly-many-one-red-consistent-fin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Consistent Finite Automaton Binary Dec](consistent-finite-automaton-binary-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP](consistent-finite-automaton-binary-mem-n.md)
- [SAT reduces to CONSISTENT FINITE AUTOMATON over a binary alphabet](sat-dec-poly-many-one-red-consistent-fin.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann (2000), MINIMUM CONSISTENT FINITE AUTOMATON; Lingg, de Oliveira Oliveira and Wolf (2024).
