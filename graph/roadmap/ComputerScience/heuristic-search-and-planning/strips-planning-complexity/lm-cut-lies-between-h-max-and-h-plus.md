# LM-cut lies between h_max and h+

For a STRIPS task in positive normal form with nonnegative operator costs, every state $s$ and every tie-breaking rule,

$$
h_{\max}(s) \le h^{\mathrm{LM\text{-}cut}}(s) \le h^+(s),
$$

where $h^{\mathrm{LM\text{-}cut}}$ is [the LM-cut heuristic](the-lm-cut-heuristic.md) and $h^+(s)$ is the cost of an optimal plan of the delete relaxation from $s$. Since [$h^+(s) \le h^*(s)$](h-is-admissible-and-dominates-h-max.md), $h^{\mathrm{LM\text{-}cut}}$ is admissible: $h^{\mathrm{LM\text{-}cut}}(s) \le h^*(s)$, the cost of an optimal plan from $s$.

## Depends on

- [The LM-cut heuristic](the-lm-cut-heuristic.md)
- [h_max and h_add](h-max-and-h-add.md)
- [h+ is admissible and dominates h_max](h-is-admissible-and-dominates-h-max.md)

## Sources

- M. Helmert and C. Domshlak, "Landmarks, critical paths and abstractions: what's the difference anyway?", *Proceedings of the 19th International Conference on Automated Planning and Scheduling (ICAPS 2009)*, AAAI Press, 2009, 162–169, <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>:
  - the abstract: "we introduce a new admissible heuristic called the landmark cut heuristic";
  - the Introduction: hLM-cut "can alternatively be viewed as a landmark heuristic, a cost partitioning scheme for additive hmax, or an approximation to the (intractable) optimal relaxation heuristic h+";
  - Preliminaries: "Note that all additive hmax heuristics are admissible heuristics for Π+ and hence dominated by h+.";
  - the proof of Theorem 4: each cut gives an elementary landmark heuristic $h_1$ and a remaining $h_{\max}$ heuristic $h_2$ with "hmax (I) ≤ h1 (I) + h2 (I)", condition (b), and the reduction is applied recursively.
