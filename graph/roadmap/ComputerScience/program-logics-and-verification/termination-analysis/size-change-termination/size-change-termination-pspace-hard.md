# Size-change termination is PSPACE-hard

Every decision problem in PSPACE has a polynomial-time many-one reduction to the size-change decision problem for graph sets. For each such problem a polynomial-time computable map takes each input to an explicit finite description of a set of size-change graphs. The input is a yes-instance if and only if every infinite multipath of the resulting instance has a thread with infinitely many strict arcs.

## Depends on

- [The size-change decision problem for graph sets](size-change-decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Nondeterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Universality of nondeterministic finite automata is PSPACE-complete](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/decision-problems-for-finite-automata/universality-of-finite-automata-is-pspace-complete.md)
- [Transitivity of polynomial-time many-one reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- A. M. Ben-Amram, [*Size-Change Termination, Monotonicity Constraints and Ranking Functions*](https://arxiv.org/pdf/1005.0253v5), Logical Methods in Computer Science 6(3:2), 2010, corrected edition, §1 (p. 3) and §4.4 (p. 16, first sentence of the proof of Theorem 4.14 and the following remark on polynomial-time reduction).
