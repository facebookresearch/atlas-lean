# Neutral fixation probability of the birth-death Moran process from a mutant set

Let `G`
be a connected finite simple graph on a vertex set `V` with at least two vertices. In the
birth-death Moran process on `G` in which mutants and residents both have fitness `1`, the mutants
started from a mutant set `S` fix with probability `φ(S) / φ(V)`, where
`φ(S) = ∑_{v ∈ S} 1 / deg v` (`potential G S`):
`BirthDeathMoran.fixationProbFrom G (fun _ => 1) (fun _ => 1) S = φ(S) / φ(V)`.

## Sources

- derived here: `S ↦ φ(S) / φ(V)` solves the first-step equations (`sum_transitionMatrix_mul_potential` with `r = 1`) and takes the values `0` at `∅` and `1` at `V`, and `BirthDeathMoran.fixationProbFrom_eq_of_harmonic` applies; L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Definition 6 (the potential).
