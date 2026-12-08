# Bounds on the genealogical divergence index and its no-migration value

For any measurable topology event on a probability
space, its probability `P₁` lies in `[0,1]` and `gdi P₁` lies in `[-1/2,1]`. These are general
bounds; they assert no attainability under a migration model.

For the no-migration multispecies coalescent, sample `a₁,a₂` from population `A` and `b` from
population `B`. The split time `τAB ≥ 0` is in expected mutations per site and
`θA = 4 N_A μ_mut > 0`. The within-`A` coalescence time `T` has exponential rate `2 / θA` in
these units. Independently, the first ancestral coalescing pair is uniform over the three
unordered pairs of sample labels. These laws and measurable random variables specify the
clock and random-joining model; the topology event is `noMigrationTopology T firstPair τAB`.

The probability of surviving to the split is `exp (-2 * τAB / θA)`, and coalescence exactly
at the split has probability zero. Thus Eq. 7 gives
`P₁ = 1 - (2/3) * exp (-2 * τAB / θA)` and `gdi P₁ = 1 - exp (-2 * τAB / θA)`, with
`P₁ ∈ [1/3,1]` and `gdi P₁ ∈ [0,1]`. Probability normalization and measurability are explicit.
The species-delimitation thresholds and the 21-state migration computation are contextual.

## Sources

- A. D. Leaché, T. Zhu, B. Rannala and Z. Yang, "The spectre of too many species", Systematic Biology 68(1) (2019), 168–181, "Heuristic Species Delimitation", Eqs. 5–7, https://doi.org/10.1093/sysbio/syy051.
