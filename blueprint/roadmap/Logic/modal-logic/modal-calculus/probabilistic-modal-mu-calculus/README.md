# Probabilistic modal mu calculus

The quantitative μ-calculus interprets formulas as degrees of truth. Its evaluation game adds Nature to the choices made by the two players in the [ordinary μ-calculus model-checking game](../../model-checking-game-for-the-modal-calculus/README.md), where truth at a state is characterized by a player's winning strategy. The [stochastic arenas used for finite reachability games](../../../../TheoryOfComputation/omega-automata-and-games/quantitative-games/stochastic-arenas-and-games.md) provide a related model.

McIver and Morgan proved the equivalence on finite PLTSs using optimal memoryless strategies. Proposition 4.18 of Mio's paper, credited there to Zielonka, states that some stochastic parity game with countably many states has no optimal strategy for either player, nor a memoryless $\varepsilon$-optimal one. A diamond or box position has one successor for each enabled transition, so it can have uncountably many successors even though Nature's distributions always have countable support. Theorem 4.14, which requires countable branching at every state, therefore does not give determinacy for these evaluation games in general. Mio instead proves equivalence on arbitrary PLTSs by induction on the formula, unfolding the game at a fixed-point binder.

The independent-product extension plays on trees, not single paths. Its equivalence theorem is proved under [Martin's axiom at $\aleph_1$](../../../../SetTheory/forcing/martin-s-axiom/martin-axiom.md), which implies the negation of the continuum hypothesis. The extension theorem uses countable PLTSs and is distinct from the arbitrary-PLTS theorem for pLμ.

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [Turn-based stochastic parity game](stochastic-parity-game.md)
- [Lower and upper values of a stochastic parity game](stochastic-parity-game-values.md)
- [The pLμ evaluation game](plmu-evaluation-game.md)
- [One-step value equations for stochastic parity games](stochastic-parity-one-step-values.md)
- [The fixed-point unfolding step for pLμ games](plmu-fixed-point-unfolding.md)
- [Denotational and game semantics of pLμ coincide on all PLTSs](plmu-game-denotation-equivalence.md)
- [Denotational and game semantics of pLμ⊙ under Martin's axiom](plmu-independent-product-equivalence.md)
- [Embedding Boolean modal fixed points and PCTL in the threshold μp-calculus](mu-p-calculus-expresses-pctl.md)

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), §1, pp. 2–3 (the earlier finite-model result of McIver and Morgan); Theorem 4.14 and Proposition 4.18, p. 9; §§5–6, pp. 12–20.
- M. Mio, “Probabilistic modal μ-calculus with independent product”, *Logical Methods in Computer Science* 8(4:18) (2012), doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), Theorem 2.10, p. 7 ($\mathrm{MA}(\aleph_1)$ and its implication $\neg\mathrm{CH}$); Theorem 5.5, p. 19; §8.1, p. 34.
