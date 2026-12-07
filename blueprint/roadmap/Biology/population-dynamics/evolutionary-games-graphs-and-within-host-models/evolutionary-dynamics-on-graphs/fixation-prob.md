# Fixation probability of the death-Birth Moran process

**Fixation probability of the death-Birth Moran process** (Tkadlec, Pavlogiannis,
Chatterjee and Nowak 2020, Model section): the probability `ρ_dB` that a single mutant of fitness
`r`, placed at a uniformly random vertex of the weighted graph `W` on `N` vertices, reaches
fixation under death-Birth updating, `ρ_dB = (1/N) ∑_v ρ({v})`. Here `ρ(S)` (`fixationProbFrom`)
is the limit as `n → ∞` of `Pⁿ(S, V)`, where `P = transitionMatrix W r` and `V` is the set of all
vertices.

For nonnegative weights, `r > 0`, a nonempty vertex set and an in-neighbour of positive weight at
every vertex, `P` is a transition matrix and the all-mutant state `V` is absorbing, so `Pⁿ(S, V)`
is the probability that the process started from the mutant set `S` reaches fixation within `n`
steps. It increases with `n` (`monotone_pow_apply_univ`) and converges
(`tendsto_fixationProbFrom`), its limit is the probability of fixation, and `ρ_dB` lies between
`0` and `1` (`fixationProb_nonneg`, `fixationProb_le_one`). The definition is total: otherwise
the limit may fail to exist, and `limUnder` then gives an unspecified value; for an empty
vertex set the formula gives `0`.

## Sources

- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Model section.
