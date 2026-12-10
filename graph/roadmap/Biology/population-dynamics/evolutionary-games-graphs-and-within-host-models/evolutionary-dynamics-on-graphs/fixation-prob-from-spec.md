# Absorption in the birth-death Moran process with node-dependent fitness

Let `G` be a
finite simple graph on a nonempty vertex set `V`, and let the fitness values `a u` of a mutant and
`b u` of a resident be positive at every vertex `u`. Then `P = transitionMatrix G a b` is a
stochastic matrix, the states `∅` and `V` are absorbing (`P(∅, ∅) = P(V, V) = 1`), and for every
mutant set `S` the entry `Pⁿ(S, V)` increases with `n` to `ρ(S) = fixationProbFrom G a b S`. As
`V` is absorbing, `Pⁿ(S, V)` is the probability that the process started from `S` has fixed by
step `n`, and `ρ(S)` is the probability that it fixes. These fixation probabilities solve the
first-step equations `ρ(S) = ∑_T P(S, T) ρ(T)` for every `S`, with `ρ(∅) = 0` and `ρ(V) = 1`.

## Sources

- K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eqs. (15)–(16) (the fixation probability `ρ_A(x)` from a configuration `x`); the statement is derived here.
