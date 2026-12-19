# Relaxed reachable set

Let a STRIPS task be in [positive normal form](positive-normal-form-of-a-strips-task.md). The *relaxed reachable set* from a [state](../propositional-strips-semantics/state.md) $s$ is the set at which the sequence

$$R_0 = s, \qquad R_{i+1} = R_i \cup \bigcup \{\mathrm{add}(o) : o \text{ an operator of the task with } \mathrm{pre}(o) \subseteq R_i\}$$

becomes constant. Since the $R_i$ increase and all lie in the finite set $s \cup \bigcup_o \mathrm{add}(o)$, the union over the operators of the task, the sequence becomes constant after finitely many steps.

## Depends on

- [Positive normal form of a STRIPS task](positive-normal-form-of-a-strips-task.md)
- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)

## Remarks

The source's claims beyond the statement above. Helmert describes relaxed planning graphs, which "represent which variables in $\Pi^+$ can be reached and how", with "variable layer $V^0$ contains the variable vertex $v^0$ for all $v \in I$", "action layer $A^{i+1}$ contains the action vertex $a^{i+1}$ for action $a$ if $V^i$ contains the vertex $v^i$ for all $v \in \mathrm{pre}(a)$" and "variable layer $V^{i+1}$ contains the variable vertex $v^{i+1}$ if previous variable layer contains $v^i$, or previous action layer contains $a^{i+1}$ with $v \in \mathrm{add}(a)$"; the "graph can be constructed for arbitrary many layers but stabilizes after a bounded number of layers" (Foundations of Artificial Intelligence, Chapter F4, slides "Relaxed Planning Graphs" and "Relaxed Planning Graphs (Continued)"; only the typesetting of the symbols is changed).

## Sources

- M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides of spring 2026, Chapter F4, "Automated Planning: Delete Relaxation Heuristics" (May 4, 2026): relaxed planning graphs, whose variable layers $V^0, V^1, \dots$ start from the variables true in the initial state, add the add effects of the actions whose preconditions lie in the previous layer, and stabilize "after a bounded number of layers". <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
