# DCJ breakpoint cycles versus random transpositions

Use the mechanistic DCJ model of expected breakpoints after random DCJ operations: a genome is a perfect matching of $n$ adjacencies (observed, telomeric and fictional), evolving by uniformly random DCJs. The **breakpoint graph** of $G$ and $G_k$ is the union of their adjacencies, a disjoint union of alternating cycles; the **real** breakpoint graph uses the telomere correspondence inherited from the evolutionary process, and the **observed** one closes the paths of observed adjacencies with telomeric and fictional elements so as to maximize the number of cycles; the two cycle counts differ by $o(n)$.

**Theorem.** Let $BCy_k$ be the number of cycles of the breakpoint graph between $G$ and $G_k$ obtained by $k$ random DCJs, and $Cy_k$ the number of cycles of a permutation of $n$ elements obtained from the identity by $k$ uniformly random transpositions. Then

$$\mathbb E[BCy_k] = \mathbb E[Cy_k] + o(n),$$

for the real and the observed breakpoint graph alike. More precisely, for the real breakpoint graph, $\mathbb E[BCy_k] \le \mathbb E[Cy_k] \le \mathbb E[BCy_k] + O(k/\sqrt n)$ for $k \ge \sqrt n$; the observed graph differs from it by $o(n)$ cycles (the coupling bound $BCy_k \le Cy_k$ fails for it: for $k = 1$, a DCJ exchanging the telomeres of two telomeric adjacencies changes no observed adjacency, so the observed graph keeps $n$ cycles while $Cy_1 = n - 1$). Only $k = O(n \log n)$ is informative before saturation, so the error is $o(n)$.

**Corollary.** Let $Co_k$ be the number of connected components after adding $k$ uniformly random edges (parallel edges allowed) to $n$ isolated vertices. Berestycki and Durrett proved $\mathbb E[Cy_k] = \mathbb E[Co_k] + O(\sqrt n)$; combined with the theorem,

$$\mathbb E[BCy_k] = \mathbb E[Co_k] + o(n).$$

So both the exact Eriksen–Hultman formula for $\mathbb E[Cy_k]$ and the expected component count $\mathbb E[Co_k]$ approximate the expected number of DCJ breakpoint-graph cycles within $o(n)$. The source proves no error bound for the computable tree-count series that Berestycki and Durrett use as a proxy for $\mathbb E[Co_k]$, nor for the DCJ distances obtained by inverting these expectations; those are compared only in simulations.

## Depends on

- [Exact expected number of breakpoints under DCJ](exact-expected-number-of-breakpoints-under-dcj.md)
- [DCJ distance estimator from breakpoints](dcj-distance-estimator-from-breakpoints.md)
- [Binary-sequence coding of DCJ breakpoints](binary-sequence-coding-of-dcj-breakpoints.md)
- [Number of cycles of a permutation](../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/cycle-quotient-count.md)

## Expansion

Couple the processes by identifying adjacencies with permutation elements and applying the transposition $(a\,b)$ whenever the DCJ cuts adjacencies $a, b$. If $a, b$ lie in different breakpoint cycles both processes fuse two cycles. If they lie in one cycle, the transposition always splits it, while the DCJ splits it with probability $1/2$ and otherwise only reorders it; hence breakpoint cycles never outnumber permutation cycles. The discrepancy comes only from the non-splitting DCJ moves; a cycle of any size at most $\sqrt n$ is created by such a move with probability less than $1/\sqrt n$ per step, while at most $\sqrt n$ cycles have size at least $\sqrt n$, which bounds the expected gap after $k \ge \sqrt n$ steps by $O(k/\sqrt n)$. DCJ is thus a coagulation–fragmentation–nothing process sandwiched between random transpositions (coagulation–fragmentation) and random graphs (coagulation–nothing).

## Sources

- P. Biller, L. Guéguen, E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, sections "Breakpoint graphs", Theorem 2 and its proof, Theorem 3 (after Berestycki–Durrett) and the Corollary, <https://doi.org/10.1186/1471-2105-16-S14-S7>, PMCID PMC4602343.
