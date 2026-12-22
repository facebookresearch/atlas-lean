# The additive heuristic h_add with unit costs

Let $V$ be the finite atom set of a STRIPS task in positive normal form, $O$ its finite set of
operators and $G \subseteq V$ its goal. Every operator costs $1$. For a state $s \subseteq V$,
the additive heuristic uses atom costs $g_s : V \to [0,\infty]$ given by the equations

$$
g_s(p) =
\begin{cases}
0 & p \in s, \\
\displaystyle\min_{o \in O :\,p \in \mathrm{add}(o)}
\left(1 + \sum_{q \in \mathrm{pre}(o)} g_s(q)\right) & p \notin s.
\end{cases}
$$

Here $\mathrm{pre}(o)$ is the set of preconditions of $o$ and $\mathrm{add}(o)$ its add list.
Initialize each atom cost to $0$ on $s$ and $\infty$ elsewhere. Mark just the atoms in $s$ as
reached. Scan the operators repeatedly. Whenever all preconditions of $o$ have been reached, mark its add
list as reached and replace each cost there by the smaller of its current value and one plus the
sum of the current precondition costs. Stop when no cost changes. With these costs, set

$$
h_{\mathrm{add}}(s) = \sum_{p \in G} g_s(p).
$$

The minimum over no operators is $\infty$ and a sum over no preconditions or goals is $0$.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Applicable STRIPS operator](../propositional-strips-semantics/applicable.md)
- [Delete relaxation](delete-relaxation.md)

## Proof depends on

None.

## Sources

- B. Bonet and H. Geffner, *Planning as Heuristic Search*, Artificial Intelligence 129 (2001), [authors' copy](https://bonetblai.github.io/reports/hsp-aij.pdf), §3, pp. 3–4, S1–S6, and §4, pp. 4–5, (1)–(4) and footnote 6: unit costs, atom updates, empty minimum and sums over preconditions and goals.
- Additional reading: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, [F4. Automated Planning: Delete Relaxation Heuristics](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf), 4 May 2026, slides 9 and 13: the planning graph formulation of the sum rule.
