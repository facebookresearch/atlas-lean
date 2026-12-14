# A* with h_max or LM-cut finds optimal plans

Let a well-formed STRIPS task in positive normal form have operator costs at least $1$, and consider the deterministic search problem it induces ([STRIPS planning as search](strips-planning-as-search.md)), whose solutions are the task's plans from its initial state in the strict sense of that page (each operator applicable in turn), with the same cost. On this problem:

1. A* graph search without reopening, with $h_{\max}$, returns a cost-optimal plan whenever a plan
   exists, by the consistent-heuristic case of the A* graph theorem;
2. A* tree search, or A* graph search with reopening, with $h^{\mathrm{LM\text{-}cut}}$ returns a cost-optimal
   plan whenever a plan exists, by the admissible-heuristic case.

Both heuristics are $\infty$ on states from which the goal is not relaxed reachable; such states can be
pruned, since no plan passes through them. The bridge states only the encoding; costs, consistency and
reopening assumptions are those of the A* pages.

## Depends on

- [STRIPS planning as search](strips-planning-as-search.md)
- [h_max and h_add](h-max-and-h-add.md)
- [LM-cut heuristic](lm-cut-heuristic.md)

## Proof depends on

- [A* graph search: consistency, monotone f and reopening](../a-search-algorithm/a-graph-search-consistency-monotone-f-and-reopening.md)
- [A* tree search is optimal under an admissible heuristic](../a-search-algorithm/a-tree-search-is-optimal-under-an-admissible-heuristic.md)

## Sources

- M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference anyway?*, ICAPS 2009, Preliminaries: "All common heuristic search algorithms for optimal planning require admissible heuristics"; the abstract introduces "a new admissible heuristic called the landmark cut heuristic", $h^{\mathrm{LM\text{-}cut}}$. The bridge itself follows from the A\* theorems applied to the induced search problem. <https://ai.dmi.unibas.ch/_files/teaching/hs19/po/misc/helmert-domshlak-icaps2009.pdf>
- M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides of spring 2026, Chapter F4, "Automated Planning: Delete Relaxation Heuristics" (May 4, 2026): "hmax is admissible and consistent; hadd is neither." <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
