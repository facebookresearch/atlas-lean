# h_add can overestimate the optimal plan cost

There exist a finite STRIPS task in positive normal form with all operator costs equal to $1$
and a state $s$ of that task such that

$$
h_{\mathrm{add}}(s) > h^*(s),
$$

where $h_{\mathrm{add}}$ is the additive heuristic and $h^*(s)$ is the minimum plan cost from
$s$, taken to be $\infty$ if there is no plan. Thus the additive heuristic is not admissible in
general, even for unit costs.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Delete relaxation](delete-relaxation.md)
- [Admissibility of a STRIPS heuristic](admissibility-of-a-strips-heuristic.md)
- [The additive heuristic h_add with unit costs](h-add-unit-costs.md)

## Proof depends on

None.

## Sources

- B. Bonet and H. Geffner, *Planning as Heuristic Search*, Artificial Intelligence 129 (2001), [authors' copy](https://bonetblai.github.io/reports/hsp-aij.pdf), §3, pp. 3–4, S1–S6, and §4, p. 5, paragraph following (4): the additive estimate can exceed the true cost in the unit-cost setting.
- Additional reading: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, [F4. Automated Planning: Delete Relaxation Heuristics](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf), 4 May 2026, slide 17: non-admissibility in general.
