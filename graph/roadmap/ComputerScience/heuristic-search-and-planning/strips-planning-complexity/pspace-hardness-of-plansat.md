# PLANSAT is PSPACE-hard

PLANSAT is the problem of deciding whether a [propositional STRIPS task](../propositional-strips-semantics/task.md), given by its finite sets of conditions, operators, initial state and positive and negative goals, [has a plan](../propositional-strips-semantics/plan-exists.md). Every language decided by a deterministic Turing machine in polynomial space reduces in polynomial time to PLANSAT. PLANSAT remains PSPACE-hard when every operator has at most two preconditions, all of them positive, and at most two postconditions (Bylander).

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [Existence of a valid STRIPS plan](../propositional-strips-semantics/plan-exists.md)

## Remarks

The source's claims beyond the statement above. Bylander states "Theorem 3.1 PLANSAT is PSPACE-complete." and, after noting that "none of the above operators requires more than two positive preconditions and two postconditions", Corollary 3.2, the same for operators limited to two positive preconditions and two postconditions (Section 3.1). For the membership half see [PLANSAT is in PSPACE](plansat-is-in-pspace.md).

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204; read in the author version of March 7, 1994, <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>: Section 2.1 (instances $\langle P, O, I, G \rangle$, operators with positive and negative pre- and postconditions, the result of applying a sequence of operators, solutions and PLANSAT) and Section 3.1 (Theorem 3.1, its proof, and Corollary 3.2 with the remark preceding it).
