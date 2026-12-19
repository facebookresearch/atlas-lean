# PLANSAT with two positive preconditions and two postconditions is PSPACE-hard

Let $\mathrm{PLANSAT}^{2+}_{2}$ be the decision problem that accepts a list of Booleans $x$ exactly when $x$ decodes to an instance of [PLANSAT](plansat.md) that PLANSAT accepts and in which every operator has at most two preconditions, all of them positive, and at most two postconditions; it rejects every other list. $\mathrm{PLANSAT}^{2+}_{2}$ is PSPACE-hard: every decision problem in [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) has a [polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) to $\mathrm{PLANSAT}^{2+}_{2}$.

## Depends on

- [PLANSAT as a decision problem](plansat.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. After noting that "none of the above operators requires more than two positive preconditions and two postconditions", Bylander states "Corollary 3.2 $\mathrm{PLANSAT}^{2+}_{2}$ is PSPACE-complete." (Section 3.1), where "$\mathrm{PLANSAT}^{2+}_{2}$ denotes PLANSAT with operators limited to two positive preconditions and two postconditions" (Section 3); only the typesetting of $\mathrm{PLANSAT}^{2+}_{2}$ is changed in these quotations. For unrestricted operators see [PLANSAT is PSPACE-hard](pspace-hardness-of-plansat.md).

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204; read in the author version of March 7, 1994, <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>: Section 3 (the notation for restricted PLANSAT) and Section 3.1 (the proof of Theorem 3.1, the remark following it, and Corollary 3.2).
