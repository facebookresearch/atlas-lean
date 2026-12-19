# PLANSAT as a decision problem

An instance of PLANSAT is a [STRIPS task](../propositional-strips-semantics/task.md) over the atoms $0, \dots, N-1$ for a natural number $N$: Bylander's $\langle P, O, I, G \rangle$ with condition set $P = \{0, \dots, N-1\}$, given by $N$, the list $O$ of operators, the initial state $I \subseteq P$ and the positive and negative goals $G_+, G_- \subseteq P$. Instances are written as lists of Booleans under the canonical bitstring encoding of these tuples. The PLANSAT decision problem accepts a list of Booleans $x$ exactly when $x$ decodes to an instance that is a [well-formed STRIPS task](../propositional-strips-semantics/well-formed-2.md) and [has a plan](../propositional-strips-semantics/plan-exists.md); it rejects every list that does not decode to an instance.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [Well-formed STRIPS task](../propositional-strips-semantics/well-formed-2.md)
- [Existence of a valid STRIPS plan](../propositional-strips-semantics/plan-exists.md)

## Remarks

Bylander defines: "PLANSAT is defined as the decision problem of determining whether an instance of propositional STRIPS planning is satisfiable." (Section 2.1).

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204; read in the author version of March 7, 1994, <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>: Section 2.1 (instances $\langle P, O, I, G \rangle$ with satisfiable pre- and postconditions and goals, the result of applying a sequence of operators, solutions and PLANSAT).
