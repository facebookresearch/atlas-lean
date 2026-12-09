# Extremal lower bounds between sampled orders

Let $H$ be a fixed finite simple graph with no isolated vertex. Suppose natural orders $N_j$ tend to infinity and $N_{j+1}\le 2N_j$ for every sufficiently large $j$. If for some $\gamma>0$ one has $\operatorname{ex}(N_j;H)\ge N_j^\gamma$ eventually, then $\operatorname{ex}(n;H)\ge2^{-\gamma}n^\gamma$ for every sufficiently large natural $n$. Real powers are used. There is no requirement that the sequence be strictly increasing: first crossing provides consecutive bracketing orders.

## Remarks

Erdős Problem #146 asks whether $\operatorname{ex}(n;H)\ll n^{2-1/r}$ for every bipartite $r$-degenerate graph $H$. Its record (T. F. Bloom, [Erdős Problem #146](https://www.erdosproblems.com/146), page last edited 31 August 2026, read 9 December 2026) states: "This was disproved by an internal model at OpenAI, which constructed a connected bipartite $2$-degenerate $H$ such that $\mathrm{ex}(n;H)\gg n^{3/2+c}$ for some constant $c>0$."

## Depends on

- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers"), §8 (pp. 246–248), the last step of the proof of Theorem 1.2, made there for the chapter's own sampled orders and forbidden graph.
- Claimed statement: in the formal development in openai/ten-proofs at commit 94bc0feb, [Order growth, bounded ratio and bracketing](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18324-L18440) and [Padding transfer using absence of isolated vertices](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18478-L18540).
