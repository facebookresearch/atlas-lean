# PLANSAT is PSPACE-hard

[PLANSAT](plansat.md) is PSPACE-hard: every decision problem in [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) has a [polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) to PLANSAT.

## Depends on

- [PLANSAT as a decision problem](plansat.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Bylander states "Theorem 3.1 PLANSAT is PSPACE-complete." (Section 3.1). For the membership half see [PLANSAT is in PSPACE](plansat-is-in-pspace.md), and for operators limited to two positive preconditions and two postconditions see [PLANSAT with two positive preconditions and two postconditions is PSPACE-hard](plansat-with-two-positive-preconditions-and-two-postconditions-is-pspace-hard.md).

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204; read in the author version of March 7, 1994, <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>: Section 2.1 (instances $\langle P, O, I, G \rangle$, operators with positive and negative pre- and postconditions, the result of applying a sequence of operators, solutions and PLANSAT) and Section 3.1 (Theorem 3.1 and its proof).
