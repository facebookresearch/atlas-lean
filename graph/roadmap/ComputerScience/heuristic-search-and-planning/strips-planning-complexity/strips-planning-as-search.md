# STRIPS planning as search

Let a [STRIPS task](../propositional-strips-semantics/task.md) be [well-formed](../propositional-strips-semantics/well-formed-2.md) and in positive normal form, that is, no operator has a negative precondition and the set of negative goals is empty, and let each operator $o$ carry a cost $\mathrm{cost}(o) \in [0, \infty)$. The task induces the [deterministic search problem](../search-problems-and-uninformed-search/deterministic-search-problem.md) whose states are the finite sets of atoms and whose initial state is the task's initial state; the actions at a state $s$ are the operators of the task [applicable](../propositional-strips-semantics/applicable.md) in $s$, an action $o$ leads to the [progression](../propositional-strips-semantics/apply.md) $o(s) = (s \cup \mathrm{add}(o)) \setminus \mathrm{del}(o)$ at step cost $\mathrm{cost}(o)$, and the goal predicate is being a [goal state](../propositional-strips-semantics/is-goal-state.md). Its transitions are those of the [labelled transition system of the task](../propositional-strips-semantics/to-lts.md), and since the task is well-formed, $o(s) = (s \setminus \mathrm{del}(o)) \cup \mathrm{add}(o)$ ([add-then-delete equals delete-then-add for disjoint effects](../propositional-strips-semantics/apply-eq-delete-first-of-disjoint.md)). A solution from a state $s$ is thus an *$s$-plan*: a sequence of operators that [executes](../propositional-strips-semantics/executes.md) from $s$, each operator applicable in turn, to a goal state; its cost is the sum of the costs of its operators.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [Well-formed STRIPS task](../propositional-strips-semantics/well-formed-2.md)
- [STRIPS task as a labelled transition system](../propositional-strips-semantics/to-lts.md)
- [Goal state of a STRIPS task](../propositional-strips-semantics/is-goal-state.md)
- [Strict execution of a STRIPS plan](../propositional-strips-semantics/executes.md)
- [Add-then-delete equals delete-then-add for disjoint effects](../propositional-strips-semantics/apply-eq-delete-first-of-disjoint.md)
- [Deterministic search problem](../search-problems-and-uninformed-search/deterministic-search-problem.md)

## Proof depends on

None.

## Sources

- M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference anyway?*, ICAPS 2009, Preliminaries: Definition 1 (planning tasks with preconditions, add and delete effects and costs $\mathrm{cost}(o) \in \mathbb{R}^+_0$), the application $s[o] = (s \setminus \mathrm{del}(o)) \cup \mathrm{add}(o)$, defined when $\mathrm{pre}(o) \subseteq s$, "A plan for a state $s$ ($s$-plan …) is an operator sequence $\pi$ such that $s[\pi]$ is defined and satisfies all goals", and its cost $\sum_i \mathrm{cost}(o_i)$. <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>
- M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides of spring 2026: Chapter F2, "Automated Planning: Planning Formalisms" (April 29, 2026), Definition (state space induced by STRIPS planning task), with states $2^V$, the task's actions and costs, transitions $s \xrightarrow{a} s'$ iff $\mathrm{pre}(a) \subseteq s$ and $s' = (s \setminus \mathrm{del}(a)) \cup \mathrm{add}(a)$, initial state $I$ and goal states those with $G \subseteq s$; and Chapter F1, "Automated Planning: Introduction" (April 27, 2026), where a plan is "a solution for the described state space (sequence of actions from initial state to goal)". <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f02-handout4.pdf>, <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f01-handout4.pdf>
