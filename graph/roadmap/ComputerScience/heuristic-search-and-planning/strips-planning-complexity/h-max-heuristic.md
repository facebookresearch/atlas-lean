# The maximum heuristic h_max

Fix a STRIPS task in positive normal form with finite atom set $V$, finite operator set $O$, goal
$G \subseteq V$ and operator costs $w : O \to [0,\infty)$. For a state $s \subseteq V$, the cost
function $c_s : V \to [0,\infty]$ is the pointwise greatest solution of

$$
c_s(p) =
\begin{cases}
0 & p \in s, \\
\displaystyle\min_{o \in O :\,p \in \mathrm{add}(o)}
\left(w(o) + \max_{q \in \mathrm{pre}(o)} c_s(q)\right) & p \notin s.
\end{cases}
$$

Here $\mathrm{add}(o)$ is the set of atoms added by $o$ and $\mathrm{pre}(o)$ its set of
preconditions. The maximum heuristic is

$$
h_{\max}(s) = \max_{p \in G} c_s(p).
$$

An empty minimum is $\infty$. An empty maximum is $0$, both for an operator with no preconditions
and for an empty goal.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Delete relaxation](delete-relaxation.md)
- [Greatest fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

None.

## Sources

- M. Helmert and C. Domshlak, *Landmarks, Critical Paths and Abstractions: What's the Difference Anyway?*, ICAPS 2009, [authors' copy](https://ai.dmi.unibas.ch/papers/helmert-domshlak-icaps2009.pdf), PDF p. 2, Definition 1 and “Relaxation heuristics”: costs, maximal solution and empty extrema.
- Additional reading: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, [F4. Automated Planning: Delete Relaxation Heuristics](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf), 4 May 2026, slides 9 and 13: the planning graph formulation of the maximum rule.
