# h_max is admissible

For every finite STRIPS task in positive normal form with nonnegative real operator costs, the
maximum heuristic is admissible. For every state $s$, including those unreachable from the
initial state,

$$
h_{\max}(s) \le h^*(s),
$$

where $h^*(s)$ is the minimum cost of a plan from $s$, or $\infty$ if no plan exists.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Delete relaxation](delete-relaxation.md)
- [Admissibility of a STRIPS heuristic](admissibility-of-a-strips-heuristic.md)
- [The maximum heuristic h_max](h-max-heuristic.md)

## Proof depends on

- [h+ is admissible and dominates h_max](h-is-admissible-and-dominates-h-max.md)

## Sources

- M. Helmert and C. Domshlak, *Landmarks, Critical Paths and Abstractions: What's the Difference Anyway?*, ICAPS 2009, [authors' copy](https://ai.dmi.unibas.ch/papers/helmert-domshlak-icaps2009.pdf), PDF p. 2, Definition 1, “Heuristics” and “Relaxation heuristics”: admissibility via the optimal relaxed plan cost.
- Additional reading: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, [F4. Automated Planning: Delete Relaxation Heuristics](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf), 4 May 2026, slide 17: admissibility of $h_{\max}$.
