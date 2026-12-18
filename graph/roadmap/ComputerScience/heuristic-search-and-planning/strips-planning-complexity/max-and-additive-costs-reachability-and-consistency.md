# Max and additive costs, reachability and consistency

For STRIPS tasks in positive normal form with nonnegative real operator costs, this node covers
cost propagation for $h_{\max}$ and $h_{\mathrm{add}}$, its relation to relaxed reachability and
the consistency of the resulting heuristics.

## Expansion

The following parts remain:

1. Define $h_{\mathrm{add}}$ for arbitrary nonnegative real costs by the pointwise greatest solution of the additive equations, replacing $1$ by the operator cost.
2. Relate both greatest solutions to iteration from $0$ on the atoms of the given state and $\infty$ elsewhere, including zero-cost cycles.
3. Characterize when each heuristic is infinite in terms of failure of relaxed goal reachability.
4. Describe STRIPS planning as a search problem and define consistency for heuristics on that problem.
5. Establish consistency of $h_{\max}$ and failure of consistency in general for $h_{\mathrm{add}}$.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Delete relaxation](delete-relaxation.md)
- [Greatest fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)
- [Admissibility of a STRIPS heuristic](admissibility-of-a-strips-heuristic.md)
- [The maximum heuristic h_max](h-max-heuristic.md)
- [The additive heuristic h_add with unit costs](h-add-unit-costs.md)
- [h_max is admissible](h-max-is-admissible.md)
- [h_add can overestimate the optimal plan cost](h-add-can-overestimate.md)

## Sources

- B. Bonet and H. Geffner, *Planning as Heuristic Search*, Artificial Intelligence 129 (2001), [authors' copy](https://bonetblai.github.io/reports/hsp-aij.pdf), §§3–4, pp. 3–5, S1–S6, (1)–(4), footnote 6 and the paragraph following (4): the unit-cost additive heuristic and its non-admissibility.
- M. Helmert and C. Domshlak, *Landmarks, Critical Paths and Abstractions: What's the Difference Anyway?*, ICAPS 2009, [authors' copy](https://ai.dmi.unibas.ch/papers/helmert-domshlak-icaps2009.pdf), PDF p. 2, Definition 1, “Heuristics” and “Relaxation heuristics”: the maximum heuristic and admissibility with nonnegative costs.
- Additional reading: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, [F4. Automated Planning: Delete Relaxation Heuristics](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf), 4 May 2026, slides 9 and 13 on the planning graph cost updates and slide 17 on admissibility and consistency.
