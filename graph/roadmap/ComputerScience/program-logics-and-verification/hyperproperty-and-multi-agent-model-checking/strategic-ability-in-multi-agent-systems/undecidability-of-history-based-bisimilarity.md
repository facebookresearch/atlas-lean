# Undecidability of alternating bisimilarity for finite games with imperfect information

Belardinelli, Dima, Malvone and Tiplea state in Theorem 5 that no algorithm decides the finite iCGS bisimilarity problem. The reduction in §6 uses the fixed player set $I=\{1,2,3\}$ and coalition $A=\{1,2\}$: even with these fixed, its outline concludes that no algorithm halts on every input and answers yes exactly when the two games are $A$-bisimilar.

## Depends on

- [The finite iCGS bisimilarity problem](finite-icgs-bisimilarity-problem.md)
- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [History-based alternating bisimulation](history-based-alternating-bisimulation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The reduction still needs the results below.

## Expansion

- Supply undecidability of nonhalting for deterministic Turing machines started on a blank tape, the source problem in §6. The existing page [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md), for codes of partial recursive functions on given inputs, is the starting point for this step.
- State the machine game $G_M$ of §6 and the encoding of tape cells and cell boundaries by runs. Section 6 credits the underlying construction to Dima and Tiplea (2011, reference 12 there). Show that players $1,2$ can avoid the error state exactly for a nonhalting computation.
- Give the comparison game $G_S$ of Figure 3, including the choices of player $3$. For Lemma 3, show that always playing $(\mathrm{ok},\mathrm{ok})$ avoids the error state and that any strategy avoiding it must play that pair at every history reachable from the initial state under that strategy. This asks for agreement on reachable histories, not uniqueness as a total strategy.
- For a nonhalting computation, construct a relation $R$ from histories of $G_M$ to histories of $G_S$ containing the initial pair. Check labels and the alternatives of players $1$ and $2$ separately in both directions. For each pair of common knowledge neighbourhoods, verify both directions of Definition 6, uniformly over all related histories in the pair:
    - For each partial strategy in $G_M$, choose one in $G_S$ whose every successor has an $R$-related successor in $G_M$ under the given strategy.
    - For each partial strategy in $G_S$, choose one in $G_M$ whose every successor has an $R$-related successor in $G_S$ under the given strategy.
- For the converse, show that the existence of such a bisimulation forces the machine to run forever on the blank tape.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: abstract (finiteness), PDF p. 1; §3, Definitions 5–6 (the two simulation conditions), PDF p. 8; §6, Theorem 5 and its proof outline (fixed players and coalition), PDF pp. 19–25, including Lemma 3 and Figure 3 (comparison game), PDF pp. 19–20, Table 1 and Figures 4–5 (machine simulation), PDF pp. 21–23, and the proposed relation and simulators, PDF pp. 24–25; attribution of the machine construction, PDF pp. 19–20 and reference 12, PDF p. 26.
