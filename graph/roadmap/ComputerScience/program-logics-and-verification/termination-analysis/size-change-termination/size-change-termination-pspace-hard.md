# Size-change termination is PSPACE-hard

Every decision problem in PSPACE has a polynomial-time many-one reduction to the size-change decision problem for graph sets. That is, for each such problem there is a polynomial-time computable map taking each input to the list of Booleans that encodes an instance of the size-change decision problem for graph sets. The input is a yes-instance if and only if every infinite multipath of the resulting instance has a thread with infinitely many strict arcs.

## Depends on

- [The size-change decision problem for graph sets](size-change-decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Sources

- A. M. Ben-Amram, [*Size-Change Termination, Monotonicity Constraints and Ranking Functions*](https://arxiv.org/pdf/1005.0253v5), Logical Methods in Computer Science 6(3:2), 2010, corrected edition, §1 (p. 3) and §4.4 (p. 16, first sentence of the proof of Theorem 4.14 and the following remark on polynomial-time reduction).
