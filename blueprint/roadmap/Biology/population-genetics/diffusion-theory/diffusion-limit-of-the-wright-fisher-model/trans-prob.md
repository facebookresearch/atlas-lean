# Trans Prob

One-step transition probabilities of the Moran model with immigration and selection, with `J`
individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool, on
the numbers `i ∈ {0, …, J}` of type-1 individuals (frequency `i / J`): from `i` to `i + 1` with
probability `P₊(i / J)`, to `i - 1` with probability `P₋(i / J)`, to `i` with probability
`1 - P₊(i / J) - P₋(i / J)`, and `0` to any other state, with `P₊ = upProb s m p` and
`P₋ = downProb s m p`.
