# Undecidability of alternating bisimilarity for finite games with imperfect information

No algorithm decides the finite iCGS bisimilarity problem. Even with player set $I=\{1,2,3\}$ and coalition $A=\{1,2\}$ fixed, no algorithm halts on every input and answers yes exactly when the two games are $A$-bisimilar.

## Depends on

- [The finite iCGS bisimilarity problem](finite-icgs-bisimilarity-problem.md)
- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [History-based alternating bisimulation](history-based-alternating-bisimulation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The reduction still needs the results below.

## Expansion

- Supply undecidability of nonhalting for deterministic Turing machines started on a blank tape, the source problem in §6.
- State the machine game $G_M$ of §6 and the encoding of tape cells and cell boundaries by runs. Section 6 credits the underlying construction to Dima and Tiplea (2011, reference 12 there). Specify the sense of uniqueness in the proof outline: players $1,2$ have a strategy avoiding the error state exactly for a nonhalting computation, and the outline describes this strategy as unique when it exists.
- Give the fixed comparison game $G_S$ of Figure 3, including the choices left to player $3$. Lemma 3 identifies the unique error-avoiding strategy for $\{1,2\}$ as always playing $(\mathrm{ok},\mathrm{ok})$.
- Complete the reduction with the functional relation and the two strategy simulators of §6: $G_M$ and $G_S$ are $\{1,2\}$-bisimilar exactly when the machine runs forever on the blank tape.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), abstract (finiteness), PDF p. 1; §6, Theorem 5 and its proof (fixed players and coalition), PDF pp. 19–25, including Lemma 3 and Figure 3 (comparison game), PDF pp. 19–20, Table 1 and Figures 4–5 (machine simulation), PDF pp. 21–23, and the relation and the two simulators, PDF pp. 24–25; attribution of the machine construction, PDF pp. 19–20 and reference 12, PDF p. 26.
- Proceedings edition of the same paper: [LICS 2020](https://doi.org/10.1145/3373718.3394784), pp. 181–194 (not read; unverified).
