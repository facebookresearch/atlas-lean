# Extremal lower bounds between sampled orders

Write $h$ for the binary entropy function, with logarithms to base two, and put $\kappa=\tfrac32-\tfrac34\log_2 3$, $A(\tau)=\kappa+\tau\log_2 3$ and $C(\tau)=2h(\tau)-1$. Let $\tau\in(0,1/2)$ and $\beta\in(0,1)$ satisfy $A(\tau)<\beta<C(\tau)$, and let $0<\delta<(\beta-A(\tau))/4$. Let $L_0\ge4$ be such that, for every $L\ge L_0$, $\eta(L)<\delta$ and $L+3\log_2\bigl(\binom L2+1\bigr)-\delta\binom L2<-1$, where $\eta(L)=O(\log_2 L/L)$ is the without-replacement correction of the chapter's Lemma 5.2. Let $s\ge2$ be an integer with $2^s\bigl(\beta-A(\tau)-2\delta\bigr)>1$, and let $H$ be the [pair-layer graph](pair-layer-graphs.md) of initial order $L_0$ and depth $s$. Fix $0<\varepsilon<\dfrac{C(\tau)-\beta}{2(1-\beta)}$ and put $N_m=\lceil 3\cdot2^{(1-\beta)m}\rceil$ for every natural $m$. If $\operatorname{ex}(N_m;H)\ge N_m^{3/2+\varepsilon}$ for every sufficiently large $m$, then $\operatorname{ex}(n;H)\ge 2^{-3/2-\varepsilon}n^{3/2+\varepsilon}$ for every sufficiently large natural $n$.

## Remarks

Erdős Problem #146 asks whether $\operatorname{ex}(n;H)\ll n^{2-1/r}$ for every bipartite $r$-degenerate graph $H$. Its record (T. F. Bloom, [Erdős Problem #146](https://www.erdosproblems.com/146), page last edited 31 August 2026, read 9 December 2026) states: "This was disproved by an internal model at OpenAI, which constructed a connected bipartite $2$-degenerate $H$ such that $\mathrm{ex}(n;H)\gg n^{3/2+c}$ for some constant $c>0$."

## Depends on

- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)
- [Pair-layer graphs](pair-layer-graphs.md)

## Expansion

The same argument gives the step for every $0<\beta<1$, every pair-layer graph of initial order at least $4$ and depth at least $1$, and every $\varepsilon>0$; derived here. More generally, and also derived here and not stated in the source: let $H$ be a fixed finite simple graph with no isolated vertex, and suppose natural orders $N_j$ tend to infinity with $N_{j+1}\le 2N_j$ for every sufficiently large $j$. If for some $\gamma>0$ one has $\operatorname{ex}(N_j;H)\ge N_j^\gamma$ for every sufficiently large $j$, then $\operatorname{ex}(n;H)\ge2^{-\gamma}n^\gamma$ for every sufficiently large natural $n$. The orders need not increase strictly: the first order above $n$ and the one before it bracket $n$.

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Counterexamples to the Compactness and Degeneracy Conjectures for Extremal Numbers"), §8, the last step of the proof of Theorem 1.2, p. 248 (the orders $N_m$ are introduced on p. 247).
- Claimed statement: in the formal development in openai/ten-proofs at commit 94bc0feb, [the sampled orders tend to infinity](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18330-L18331), [consecutive sampled orders differ by at most a factor two](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18351-L18354), [bracketing a large order between consecutive sampled orders](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18401-L18407) and [the theorem whose proof ends with this step, `twoDegenerateExtremalCounterexample`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18441-L18453) (stated there for the formal development's fixed $\beta$, `midpointBeta`); its [padding transfer using absence of isolated vertices](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18478-L18540) is a proof step.
