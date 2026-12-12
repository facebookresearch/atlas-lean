# Delete relaxation

A [STRIPS task](../propositional-strips-semantics/task.md) is in *positive normal form* when no operator has a negative precondition and the set of negative goals is empty. Each operator $o$ then has a precondition $\mathrm{pre}(o)$ (its positive preconditions), an add list $\mathrm{add}(o)$ and a delete list $\mathrm{del}(o)$, and the goal is the set of atoms that must be true. The *delete relaxation* $o^+$ of such an operator is the operator with the same precondition and add list and the empty delete list. The delete relaxation of a task in positive normal form is the task with the same initial state and goal whose operators are the $o^+$, and a *relaxed plan* is a sequence of operators of the relaxed task that [executes](../propositional-strips-semantics/executes.md) from its initial state, each operator applicable in turn, to a [goal state](../propositional-strips-semantics/is-goal-state.md). The *relaxed reachable set* from a state $s$ (the variables of the layer at which the relaxed planning graph from $s$ stabilizes) is the set at which the sequence

$$R_0 = s, \qquad R_{i+1} = R_i \cup \bigcup \{\mathrm{add}(o) : o \text{ an operator of the task with } \mathrm{pre}(o) \subseteq R_i\}$$

becomes constant; it does so after finitely many steps.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [Strict execution of a STRIPS plan](../propositional-strips-semantics/executes.md)
- [Goal state of a STRIPS task](../propositional-strips-semantics/is-goal-state.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Helmert and Röger note that "STRIPS is a special case of positive normal form" and state: "For every propositional planning task Π, there is an equivalent propositional planning task Π′ in positive normal form. Moreover, Π′ can be computed from Π in polynomial time." with the note "Equivalence here means that the transition systems induced by Π and Π′, restricted to the reachable states, are isomorphic." (Planning and Optimization, Chapter B5, Theorem (Positive Normal Form)).

## Sources

- M. Helmert and G. Röger, *Planning and Optimization*, University of Basel, lecture slides of autumn 2025, Chapter B5, "Positive Normal Form and STRIPS" (September 29, 2025): the definitions of positive operators and tasks, positive normal form and STRIPS planning tasks, and Theorem (Positive Normal Form). <https://ai.dmi.unibas.ch/_files/teaching/hs25/po/slides/po-b05-handout.pdf>
- M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides of spring 2026, Chapter F3, "Automated Planning: Delete Relaxation" (April 29, 2026): Definitions (relaxation of actions) and (relaxation of planning tasks), and the terminology of relaxed plans. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f03-handout4.pdf>
- M. Helmert, *Foundations of Artificial Intelligence*, Chapter F4, "Automated Planning: Delete Relaxation Heuristics" (May 4, 2026): relaxed planning graphs, whose variable layers $V^0, V^1, \dots$ start from the variables true in the initial state, add the add effects of the actions whose preconditions lie in the previous layer, and stabilize "after a bounded number of layers". <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
