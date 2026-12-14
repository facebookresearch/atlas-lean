# Probability of `k` equilibria in a random replicator–mutator social dilemma

For one of the
four games `G`, a real `q` and `k : ℕ`, the probability, under the uniform law on the payoff
rectangle of `G` (`payoffRectangle G`: `[1, 2] × [-1, 0]` for the Prisoner's Dilemma,
`[1, 2] × [0, 1]` for the Snow-Drift game, `[0, 1] × [-1, 0]` for the Stag Hunt and
`[0, 1] × [0, 1]` for the Harmony game), of the set of payoffs `(T, S)` for which the
replicator–mutator social dilemma with temptation `T`, sucker's payoff `S` and the matrix
`mutation q` has exactly `k` equilibria (`numEquilibria T S q = k`, with infinitely many
equilibria counted as `0`). The uniform law is Lebesgue measure restricted to the rectangle and
divided by its area, `volume[|payoffRectangle G]`.

Duong and Han's version: `T` and `S` independent and uniform on the intervals of each game
(`T ∼ U(1, 2)` and `S ∼ U(-1, 0)` for the Prisoner's Dilemma, and so on), for a mutation probability
`q` with `0 < q ≤ 1/2` in their results.

## Sources

- M. H. Duong and T. A. Han, "Statistics of the number of equilibria in random social dilemma evolutionary games with mutation", *Eur. Phys. J. B* 94 (2021), 171, §1.2 (random social dilemmas, with `T` and `S` uniform on the intervals of each game, and the probabilities of one, two and three equilibria); M. H. Duong and T. A. Han, "On equilibrium properties of the replicator–mutator equation in deterministic and random games", *Dyn. Games Appl.* 10 (2020), 641–663, §3.1 of the preprint arXiv:1904.09805v2 (the same probabilities, introduced there).
