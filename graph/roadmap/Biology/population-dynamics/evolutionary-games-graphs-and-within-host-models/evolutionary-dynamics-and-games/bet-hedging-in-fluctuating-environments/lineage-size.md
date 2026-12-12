# Lineage size in the Kelly bet-hedging model

For a fitness matrix `o`, phenotype `j`
having fitness `o i j` in environment `i`, a phenotype distribution `f` and an environment
sequence `x`, generation `t` meeting environment `x t`, the lineage size after `n` generations is
`W_n(f) = ∏_{t < n} ō_{x t}(f)`: the size of a lineage of initial size `1` whose individuals take
phenotype `j` with probability `f j`. Here `ō_i(f) = ∑ j, o i j * f j`, the entry `i` of
`o *ᵥ f`, is the mean fitness in environment `i`.

## Sources

- O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Eq. (2).
