# LM-cut lies between h_max and h+

For a STRIPS task in positive normal form with nonnegative operator costs, every state $s$ and every tie-breaking rule,

$$
h_{\max}(s) \le h^{\mathrm{LM\text{-}cut}}(s) \le h^+(s),
$$

where $h^{\mathrm{LM\text{-}cut}}$ is [the LM-cut heuristic](the-lm-cut-heuristic.md) and $h^+(s)$ is the cost of an optimal plan of the delete relaxation from $s$. Since [$h^+(s) \le h^*(s)$](h-is-admissible-and-dominates-h-max.md), $h^{\mathrm{LM\text{-}cut}}$ is admissible: $h^{\mathrm{LM\text{-}cut}}(s) \le h^*(s)$, the cost of an optimal plan from $s$.

## Depends on

- [The LM-cut heuristic](the-lm-cut-heuristic.md)
- [The maximum heuristic h_max](h-max-heuristic.md)
- [h+ is admissible and dominates h_max](h-is-admissible-and-dominates-h-max.md)

## Sources

- M. Helmert and C. Domshlak, "Landmarks, critical paths and abstractions: what's the difference anyway?", *Proceedings of the 19th International Conference on Automated Planning and Scheduling (ICAPS 2009)*, AAAI Press, 2009, 162–169, <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>:
  - The abstract and introduction compare the heuristic bounds; the preliminaries define the delete relaxation.
  - In the proof of Theorem 4, condition (b) relates the cut charge and the residual $h_{\max}$ estimate to the previous estimate. The Landmark Cut Heuristic section describes the iteration.
