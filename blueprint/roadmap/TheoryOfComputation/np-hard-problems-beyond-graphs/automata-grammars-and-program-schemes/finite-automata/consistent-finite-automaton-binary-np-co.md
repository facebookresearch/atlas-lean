# CONSISTENT FINITE AUTOMATON OVER A BINARY ALPHABET is NP-complete

The decision problem CONSISTENT FINITE AUTOMATON OVER A BINARY ALPHABET belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP](consistent-finite-automaton-binary-mem-n.md), and [SAT reduces to CONSISTENT FINITE AUTOMATON over a binary alphabet](sat-dec-poly-many-one-red-consistent-fin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Consistent Finite Automaton Binary Dec](consistent-finite-automaton-binary-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP](consistent-finite-automaton-binary-mem-n.md)
- [SAT reduces to CONSISTENT FINITE AUTOMATON over a binary alphabet](sat-dec-poly-many-one-red-consistent-fin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MINIMUM CONSISTENT FINITE AUTOMATON (binary strings; Garey and Johnson [AL8] for a general alphabet).
- J. Lingg, M. de Oliveira Oliveira and P. Wolf, "Learning from positive and negative examples: New proof for binary alphabets", Information Processing Letters 184 (2024), 106427, doi:10.1016/j.ipl.2023.106427.
- E. M. Gold, "Complexity of automaton identification from given data", Information and Control 37 (1978), 302-320, doi:10.1016/S0019-9958(78)90562-4.
