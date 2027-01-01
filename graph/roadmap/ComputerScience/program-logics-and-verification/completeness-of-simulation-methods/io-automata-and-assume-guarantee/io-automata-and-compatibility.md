# Input/output automata, strong compatibility, and parallel composition

A Lynch–Tuttle input/output automaton partitions its actions into inputs, outputs, and internal actions, is input-enabled in every state, carries a task partition for fairness, and composes in parallel across any countable strongly compatible family.

An *input/output (I/O) automaton* $A = (\mathrm{sig}(A), \mathrm{states}(A), \mathrm{start}(A), \mathrm{trans}(A), \mathrm{tasks}(A))$ extends the structure in [Untimed automata](../forward-and-backward-simulations/untimed-automata.md) and generalizes binary [input/output automata](../../../process-calculi/input-output-automata/ioautomaton.md) with a task partition and countable composition:

1. **Action signature:** $\mathrm{sig}(A) = (\mathrm{in}(A), \mathrm{out}(A), \mathrm{int}(A))$ consists of three pairwise disjoint sets of *input*, *output*, and *internal* actions. Write $\mathrm{ext}(A) = \mathrm{in}(A) \cup \mathrm{out}(A)$, $\mathrm{local}(A) = \mathrm{out}(A) \cup \mathrm{int}(A)$, and $\mathrm{acts}(A) = \mathrm{ext}(A) \cup \mathrm{int}(A)$.
2. **States and transitions:** $\mathrm{start}(A) \subseteq \mathrm{states}(A)$ is nonempty, and $\mathrm{trans}(A) \subseteq \mathrm{states}(A) \times \mathrm{acts}(A) \times \mathrm{states}(A)$ is **input-enabled**: for each $s \in \mathrm{states}(A)$ and $a \in \mathrm{in}(A)$, some $s' \in \mathrm{states}(A)$ satisfies $(s, a, s') \in \mathrm{trans}(A)$.
3. **Tasks:** $\mathrm{tasks}(A)$ is an equivalence relation on $\mathrm{local}(A)$ with at most countably many equivalence classes (used to define fair executions).

Ordinary behaviors and fairness are separate notions. A *behavior* of $A$ is the subsequence of external actions of an execution; the task partition plays no role in it and is used only to define fair executions (Lynch and Tuttle, §3.1, pp. 5–6). Only the states, start states and transitions correspond to the structure in [Untimed automata](../forward-and-backward-simulations/untimed-automata.md), whose traces are such ordinary visible sequences. That structure has a single silent label $\tau$ in place of the set $\mathrm{int}(A)$, and no task partition or fairness condition.

Generalizing binary [strong compatibility](../../../process-calculi/input-output-automata/strongly-compatible.md), a countable indexed family $\{A_i\}_{i \in I}$ of I/O automata is *strongly compatible* if for all distinct $i, j \in I$: (a) $\mathrm{out}(A_i) \cap \mathrm{out}(A_j) = \emptyset$ (at most one component controls each output), (b) $\mathrm{int}(A_i) \cap \mathrm{acts}(A_j) = \emptyset$ (internal actions are private), and (c) each action belongs to $\mathrm{acts}(A_i)$ for only finitely many $i \in I$.

Extending binary [composition of I/O automata](../../../process-calculi/input-output-automata/compose-automata.md), for a strongly compatible countable family $\{A_i\}_{i \in I}$, the *parallel composition* $A = \prod_{i \in I} A_i$ is the I/O automaton with $\mathrm{out}(A) = \bigcup_{i \in I} \mathrm{out}(A_i)$, $\mathrm{int}(A) = \bigcup_{i \in I} \mathrm{int}(A_i)$, $\mathrm{in}(A) = \bigl(\bigcup_{i \in I} \mathrm{in}(A_i)\bigr) \setminus \mathrm{out}(A)$, $\mathrm{states}(A) = \prod_{i \in I} \mathrm{states}(A_i)$, $\mathrm{start}(A) = \prod_{i \in I} \mathrm{start}(A_i)$, $\mathrm{tasks}(A) = \bigcup_{i \in I} \mathrm{tasks}(A_i)$, and a transition $(\vec s, a, \vec s') \in \mathrm{trans}(A)$ iff for each $i \in I$: $(s_i, a, s'_i) \in \mathrm{trans}(A_i)$ whenever $a \in \mathrm{acts}(A_i)$, and $s'_i = s_i$ whenever $a \notin \mathrm{acts}(A_i)$.

## Depends on

- [Untimed automata](../forward-and-backward-simulations/untimed-automata.md)
- [Input/output automaton](../../../process-calculi/input-output-automata/ioautomaton.md)
- [Strongly compatible signatures](../../../process-calculi/input-output-automata/strongly-compatible.md)
- [Composition of I/O automata](../../../process-calculi/input-output-automata/compose-automata.md)

## Proof depends on

- [Input/output automaton](../../../process-calculi/input-output-automata/ioautomaton.md)

## Sources

- N. A. Lynch and M. R. Tuttle, ["An introduction to input/output automata"](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf), *CWI Quarterly* 2(3):219–246, 1989, Sections 2–3
- N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 8, Sections 8.1–8.2
