# Update of a population of reactive strategies with mutation probability u

`N` players
hold reactive strategies `x : Fin N → [0, 1]²`. In one update, a set `R` of revising players is
drawn from the law `ρ`. Independently, each player of `R` mutates with probability `u`, taking a
new strategy drawn from the uniform law `volume` on `[0, 1]²` independently of everything else,
and otherwise imitates, taking its entry `z i` of a vector `z` drawn from the kernel `κ` at the
current strategies `x`; the players outside `R` keep their strategies. The value is the sum, over
`R` and the set `M ⊆ R` of mutating players, of `ρ R * u ^ |M| * (1 - u) ^ |R \ M|` (with
`0 ^ 0 = 1`) times the push-forward of `(ν ⊗ₘ κ) ⊗ volume^N` under the map sending
`((x, z), y)` to the vector with entries `y i` for `i ∈ M`, `z i` for `i ∈ R \ M` and `x i`
otherwise. When `ν` is a probability measure, the law of the strategies before the update, and `κ`
is a Markov kernel, `populationUpdate ρ u κ ν` is the law of the strategies after the update.

## Sources

- Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework" and Fig. 1C: a revising player mutates with probability `u` to a random strategy and otherwise imitates a random role model with a probability given by the Fermi function of the payoff difference; one randomly chosen player revises per step in the Moran-type version and all players in the Wright–Fisher-type version, and new strategies are drawn uniformly from the strategy space (Materials and Methods, "Case u = 1 (No Selection)"). The arbitrary law `ρ` and imitation kernel `κ` are a generalization made here.
