# Uniqueness of the birth-death Moran fixation probabilities on a connected graph

Let `G`
be a connected finite simple graph, and let the fitness values `a u` of a mutant and `b u` of a
resident be positive at every vertex `u`. If a function `φ` of the mutant sets satisfies
`φ(∅) = 0`, `φ(V) = 1` and the first-step equations `φ(S) = ∑_T P(S, T) φ(T)` of
`P = transitionMatrix G a b` at every state `S` other than `∅` and `V`, then `φ(S)` is the fixation
probability `fixationProbFrom G a b S` for every mutant set `S`.

## Sources

- K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eqs. (15)–(16), where the fixation probability is computed from a martingale; the uniqueness statement and its proof by the maximum principle are derived here.
