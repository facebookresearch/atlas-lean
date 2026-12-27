# h+ is admissible and dominates h_max

For a STRIPS task in positive normal form with nonnegative operator costs, let $h^*(s)$ and $h^+(s)$
be the minimum plan costs from $s$ in the original task and its delete relaxation, respectively.
Each minimum is $\infty$ if the corresponding task has no plan from $s$. For the maximum heuristic
$h_{\max}$,
$h_{\max}(s) \le h^+(s) \le h^*(s)$ for every state $s$. In particular $h^+(s) = \infty$ exactly when the
goal is not relaxed reachable from $s$, and then $h^*(s) = \infty$.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Delete relaxation](delete-relaxation.md)
- [Admissibility of a STRIPS heuristic](admissibility-of-a-strips-heuristic.md)
- [The maximum heuristic h_max](h-max-heuristic.md)

## Proof depends on

- [Relaxed solvability is polynomial and necessary](relaxed-solvability-is-polynomial-and-necessary.md)

## Sources

- M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference anyway?*, ICAPS 2009, [authors' copy](https://ai.dmi.unibas.ch/papers/helmert-domshlak-icaps2009.pdf), PDF p. 2, “Heuristics” and “Relaxation heuristics”: the idealized heuristic $h^+$, its admissibility, and $h_{\max}$ as an admissible estimate dominated by $h^+$. The authors credit $h^+$ to Hoffmann and Nebel, 2001 (not read; unverified).
