# Positive normal form of a STRIPS task

A [STRIPS task](../propositional-strips-semantics/task.md) is in *positive normal form* when no [operator](../propositional-strips-semantics/operator.md) of the task has a negative precondition and the set of negative goals is empty. Each operator $o$ of such a task then has a precondition $\mathrm{pre}(o)$ (its positive preconditions), an add list $\mathrm{add}(o)$ and a delete list $\mathrm{del}(o)$, and the goal is the set of atoms that must be true. A Bylander operator's effects are an add list and a delete list with no conditions, so they are always flat.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)

## Remarks

The source's claims beyond the statement above. Helmert and Röger define positive normal form for their propositional planning tasks, whose preconditions, effect conditions and goals are logical formulas: "A logical formula $\varphi$ is positive if no negation symbols appear in $\varphi$.", "An operator $o$ is positive if $\mathrm{pre}(o)$ and all effect conditions in $\mathrm{eff}(o)$ are positive.", "A propositional planning task $\langle V, I, O, \gamma \rangle$ is positive if all operators in $O$ and the goal $\gamma$ are positive." and "A propositional planning task is in positive normal form if it is positive and all operator effects are flat." They state: "For every propositional planning task $\Pi$, there is an equivalent propositional planning task $\Pi'$ in positive normal form. Moreover, $\Pi'$ can be computed from $\Pi$ in polynomial time." with the note "Equivalence here means that the transition systems induced by $\Pi$ and $\Pi'$, restricted to the reachable states, are isomorphic." (Planning and Optimization, Chapter B5, Definitions (Positive Formula), (Positive Operator), (Positive Propositional Planning Task) and (Positive Normal Form), and Theorem (Positive Normal Form); only the typesetting of the symbols is changed).

## Sources

- M. Helmert and G. Röger, *Planning and Optimization*, University of Basel, lecture slides of autumn 2025, Chapter B5, "Positive Normal Form and STRIPS" (September 29, 2025): the definitions of positive operators and tasks and of positive normal form, and Theorem (Positive Normal Form). <https://ai.dmi.unibas.ch/_files/teaching/hs25/po/slides/po-b05-handout.pdf>
