# The LM-cut heuristic

Let $\Pi = \langle V, O, I, G \rangle$ be a [STRIPS task in positive normal form](delete-relaxation.md) with operator costs $\mathrm{cost}(o) \ge 0$, and let $s$ be a state. First add a new fact $d$ to $s$, to $G$ and to the precondition of every operator, so that $s$ and $G$ are nonempty and every operator has a precondition; this changes no [$h_{\max}$](h-max-and-h-add.md) value. Fix a rule for breaking ties among facts. Start with $h = 0$ and costs $c_0 = \mathrm{cost}$, and for $i = 0, 1, 2, \dots$:

1. **$h_{\max}$.** Compute the $h_{\max}$ costs $c^s_i(v)$ of all facts $v$ from $s$ under the operator costs $c_i$, and $h_{\max}(s) = \max_{v \in G} c^s_i(v)$. If $i = 0$ and $h_{\max}(s) = \infty$, that is, if the goal is not relaxed reachable from $s$, then $h^{\mathrm{LM\text{-}cut}}(s) = \infty$. If $h_{\max}(s) = 0$, stop: $h^{\mathrm{LM\text{-}cut}}(s) = h$.
2. **Precondition choice.** Choose a goal fact $g \in G$ of maximal cost $c^s_i(g)$, and for every operator $o$ a precondition $p_o \in \mathrm{pre}(o)$ of maximal cost $c^s_i(p_o)$, breaking ties by the rule.
3. **Justification graph.** Its vertices are the facts, and for every operator $o$ and every $a \in \mathrm{add}(o)$ it has an arc from $p_o$ to $a$ of weight $c_i(o)$; parallel arcs are allowed.
4. **Cut.** The *goal zone* $V^*$ is the set of facts from which $g$ can be reached in the justification graph by a path of weight $0$. The *before-goal zone* $V^0$ is the set of facts that can be reached from a fact of $s$ without entering $V^*$. The cut is the set of arcs from $V^0$ to $V^*$, and $L_i$ is the set of operators inducing them.
5. **Update.** Let $m_i = \min_{o \in L_i} c_i(o)$. Add $m_i$ to $h$, and set $c_{i+1}(o) = c_i(o) - m_i$ for $o \in L_i$ and $c_{i+1}(o) = c_i(o)$ for every other operator.

**Zero-cost operators and termination.** Operators of current cost $0$ are arcs of weight $0$, so they belong to the paths that define $V^*$, and an operator in a cut always has positive current cost. An arc of weight $0$ from $V^0$ to $V^*$ would put its tail in $V^*$. Hence $m_i > 0$, each round turns at least one more operator into an operator of cost $0$, and the procedure stops after at most $|O|$ rounds. The value $h^{\mathrm{LM\text{-}cut}}(s)$ is defined relative to the fixed tie-breaking rule.

## Depends on

- [Delete relaxation](delete-relaxation.md)
- [h_max and h_add](h-max-and-h-add.md)

## Remarks

The source's claims beyond the statement above. "The computation of a single cut can be performed in O(‖Π‖), the same asymptotic time it takes to compute a single hmax estimate. The overall runtime of the procedure is then bounded by O(|O| · ‖Π‖), no worse than the time required for computing h2." (section "Discussion of the Compilation Results").

## Sources

- M. Helmert and C. Domshlak, "Landmarks, critical paths and abstractions: what's the difference anyway?", *Proceedings of the 19th International Conference on Automated Planning and Scheduling (ICAPS 2009)*, AAAI Press, 2009, 162–169, <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>.
  - Proof of Theorem 4 ("hmax to landmarks"):
    - "Without loss of generality, we assume that there exists at least one fact in I, at least one fact in G, and that each operator has at least one precondition. (If necessary, add a “dummy fact” d to I, G and all preconditions.)";
    - "we turn the goal set and all operator preconditions into singleton sets by keeping only one fact with maximal hmax cost among the set elements", then splitting operators "according to their add effects";
    - the justification graph, with "an arc from u to v with weight w iff Π″ has an operator with precondition u, add effect v and cost w. (Parallel arcs are possible …)";
    - "the goal zone V∗, consisting of all facts from which the goal fact g can be reached in GΠ″ through a path of cost 0" and "the before-goal zone V0, consisting of all facts that can be reached from I in GΠ″ without ever entering V∗";
    - "As our cut, we choose the set of all arcs from facts in V0 to facts in V∗. Let L be the set of operators inducing the cut.", with cost $c_{\min} := \min_{o \in L} \mathrm{cost}(o)$ and $\mathrm{cost}_2 := \mathrm{cost} - \mathrm{cost}_1$;
    - "The reduction is then applied recursively to h2 if h2 (I) > 0.";
    - "the set of zero cost operators is strictly larger for cost2 than for cost, so that the process terminates in polynomially many (at most |O|) steps", and the proof that $c_{\min} > 0$.
  - Theorem 4 is stated "For states with finite hmax value", and the source adds that "infinite hmax estimates can be detected in the first compilation step".
  - Section "Landmark Cut Heuristic": the procedure is applied "to standard hmax without any cost decomposition", "repeatedly computing landmarks that constitute cuts in justification graphs, until … no further cuts of nonzero cost can be found". Its results are "per-state compilations: given a state s, …".
