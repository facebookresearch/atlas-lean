# Strategic ability in multi-agent systems

Verification of what coalitions of agents can enforce in concurrent game structures under imperfect information and computational limits on strategies.

- [Model checking computationally bounded strategic ability is undecidable](computationally-bounded-strategic-ability-undecidable.md)
- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [Common knowledge on histories with perfect recall](common-knowledge-of-histories.md)
- [Partial coalition strategies and their successors](partial-coalition-strategies.md)
- [Strategy simulators for a coalition](coalition-strategy-simulators.md)
- [History-based alternating bisimulation](history-based-alternating-bisimulation.md)
- [The finite iCGS bisimilarity problem](finite-icgs-bisimilarity-problem.md)
- [Undecidability of alternating bisimilarity for finite games with imperfect information](undecidability-of-history-based-bisimilarity.md)

## Related topics

The model here uses a transition relation and records each player's own actions in histories. Compare [Concurrent Game](../../../../Logic/temporal-logic/strategy-logic/concurrent-game.md) and [ATL with strategy contexts](../../../../Logic/temporal-logic/strategy-logic/atl-with-strategy-contexts.md). For the ordinary back-and-forth condition on Kripke models see [Bisimulation](../../../../Logic/modal-logic/bisimulation/bisimulation.md).

For a nonempty coalition $A$, consider $\mathrm{ATL}^*$ with perfect recall, including the previous-time operator, with $A$ the only coalition allowed in strategic modalities. Belardinelli, Dima, Malvone and Tiplea state that $A$-bisimilar games agree on these formulas under the objective, subjective and common knowledge interpretations (Theorem 1). They give the converse for common knowledge (Theorem 3).

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), §2, Definitions 1–4 (language, model and interpretations), §3, Definitions 5–6 and Theorem 1 (preservation), and §5, Theorem 3 (common knowledge), PDF pp. 3–6, 8, 10 and 15.
- Proceedings edition of the same paper: [LICS 2020](https://doi.org/10.1145/3373718.3394784), pp. 181–194 (not read; unverified).
