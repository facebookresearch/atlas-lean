# The LM-cut heuristic

Let $\Pi = \langle V, O, I, G \rangle$ be a [STRIPS task in positive normal form](delete-relaxation.md) with operator costs $\mathrm{cost}(o) \ge 0$, and let $s$ be a state. First add a new fact $d$ to $s$, to $G$ and to the precondition of every operator, so that $s$ and $G$ are nonempty and every operator has a precondition; this changes no [$h_{\max}$](h-max-heuristic.md) value. Fix a rule for breaking ties among facts. Start with $h = 0$ and costs $c_0 = \mathrm{cost}$, and for $i = 0, 1, 2, \dots$:

1. **$h_{\max}$.** Compute the $h_{\max}$ costs $c^s_i(v)$ of all facts $v$ from $s$ under the operator costs $c_i$, and $h_{\max}(s) = \max_{v \in G} c^s_i(v)$. If $i = 0$ and $h_{\max}(s) = \infty$, that is, if the goal is not relaxed reachable from $s$, then $h^{\mathrm{LM\text{-}cut}}(s) = \infty$. If $h_{\max}(s) = 0$, stop: $h^{\mathrm{LM\text{-}cut}}(s) = h$.
2. **Precondition choice.** Choose a goal fact $g \in G$ of maximal cost $c^s_i(g)$, and for every operator $o$ a precondition $p_o \in \mathrm{pre}(o)$ of maximal cost $c^s_i(p_o)$, breaking ties by the rule.
3. **Justification graph.** Its vertices are the facts, and for every operator $o$ and every $a \in \mathrm{add}(o)$ it has an arc from $p_o$ to $a$ of weight $c_i(o)$; parallel arcs are allowed.
4. **Cut.** The *goal zone* $V^*$ is the set of facts from which $g$ can be reached in the justification graph by a path of weight $0$. The *before-goal zone* $V^0$ is the set of facts that can be reached from a fact of $s$ without entering $V^*$. The cut is the set of arcs from $V^0$ to $V^*$, and $L_i$ is the set of operators inducing them.
5. **Update.** Let $m_i = \min_{o \in L_i} c_i(o)$. Add $m_i$ to $h$, and set $c_{i+1}(o) = c_i(o) - m_i$ for $o \in L_i$ and $c_{i+1}(o) = c_i(o)$ for every other operator.

**Zero-cost operators and termination.** Arcs induced by current zero-cost operators may be used in zero-weight paths to the selected goal, and an operator in a cut always has positive current cost. An arc of weight $0$ from $V^0$ to $V^*$ would put its tail in $V^*$. Hence $m_i > 0$, each round turns at least one more operator into an operator of cost $0$, and the procedure stops after at most $|O|$ rounds. The value $h^{\mathrm{LM\text{-}cut}}(s)$ is defined relative to the fixed tie-breaking rule.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [Delete relaxation](delete-relaxation.md)
- [Admissibility of a STRIPS heuristic](admissibility-of-a-strips-heuristic.md)
- [The maximum heuristic h_max](h-max-heuristic.md)

## Remarks

Helmert and Domshlak (Discussion of the Compilation Results) bound the cost of finding one cut by $O(\lVert\Pi\rVert)$. With at most $|O|$ cuts, the resulting time bound is $O(|O|\,\lVert\Pi\rVert)$.

## Sources

- M. Helmert and C. Domshlak, "Landmarks, critical paths and abstractions: what's the difference anyway?", *Proceedings of the 19th International Conference on Automated Planning and Scheduling (ICAPS 2009)*, AAAI Press, 2009, 162–169, <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>.
  - The proof of Theorem 4 constructs a cut in the justification graph and splits off its minimum cost as a landmark charge. It also shows why this charge is positive.
  - The section on the Landmark Cut Heuristic applies the construction repeatedly at the state being evaluated, starting with the original costs. The discussion of the compilation results gives the time bound.
