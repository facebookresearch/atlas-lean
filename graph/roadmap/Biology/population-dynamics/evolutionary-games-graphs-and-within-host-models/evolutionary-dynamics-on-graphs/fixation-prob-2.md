# Fixation probability of the birth-death Moran process with node-dependent fitness

(Kaveh, McAvoy, Chatterjee and Nowak 2020): `(1/N) ∑_v ρ({v})`, where `N` is the number of
vertices of `G`, `ρ(S)` is the limit as `n → ∞` of the entry `Pⁿ(S, V)` of the `n`-th power of
`P = transitionMatrix G a b` at the all-mutant state `V`, and `a u` and `b u` are the fitness
values of a mutant and of a resident at `u`. `limUnder` gives an unspecified value where the limit
does not exist, and Lean's convention `x / 0 = 0` gives `0` for an empty vertex set. The
definition accepts any real fitness values; the source's process has positive ones.

## Sources

- K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402, Results section (the fixation probability `ρ_A` of a single, randomly placed mutant).
