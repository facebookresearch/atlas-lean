# PLANSAT as a decision problem

PLANSAT is the [decision problem](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md) that accepts a bitstring $x$ exactly when $x$ [decodes](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md), under the canonical bitstring encoding, to a quadruple $(I, G^+, G^-, O)$ whose STRIPS task is well-formed and has a plan. Here $I$, $G^+$ and $G^-$ are finite lists of natural numbers, and $O$ is a finite list of operators, each a quadruple of finite lists of natural numbers: its positive preconditions, negative preconditions, add list and delete list. The STRIPS task of the quadruple is the [STRIPS task](../propositional-strips-semantics/task.md) over the atoms $\mathbb{N}$ with initial state the set of entries of $I$, positive goals the set of entries of $G^+$, negative goals the set of entries of $G^-$ and operator list $O$, each list of an operator read as the set of its entries. Bitstrings that do not decode are rejected.

The task is [well-formed](../propositional-strips-semantics/well-formed-2.md) when no operator has an atom that is both a positive and a negative precondition, or both added and deleted, and no atom is both a positive and a negative goal: these are Bylander's conditions that preconditions, postconditions and goals be satisfiable conjunctions. The task [has a plan](../propositional-strips-semantics/plan-exists.md) when some finite sequence of operators of $O$, repetitions allowed, takes the initial state to a goal state, a state $s$ being a goal state when it contains every positive goal and no negative goal. Each operator acts on a state $s$ by $s \mapsto (s \cup \mathrm{add}) \setminus \mathrm{del}$ when $s$ contains all its positive preconditions and none of its negative preconditions, and leaves $s$ unchanged otherwise.

This is Bylander's PLANSAT, the problem of deciding whether an instance $\langle P, O, I, G \rangle$ of propositional STRIPS planning has a solution, with the conditions written as natural numbers and $P$ the set of natural numbers occurring in the quadruple.

## Depends on

- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Decoding function of a bitstring encoding](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md)
- [STRIPS task](../propositional-strips-semantics/task.md)
- [Well-formed STRIPS task](../propositional-strips-semantics/well-formed-2.md)
- [Existence of a valid STRIPS plan](../propositional-strips-semantics/plan-exists.md)

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204, <https://doi.org/10.1016/0004-3702(94)90081-7>; read in the author's accepted manuscript of 7 March 1994, marked "to appear in Artificial Intelligence", <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>, whose numbering is used: Section 2.1 (instances of propositional STRIPS planning, the function $\mathrm{Result}$, solutions, and the definition of PLANSAT).
