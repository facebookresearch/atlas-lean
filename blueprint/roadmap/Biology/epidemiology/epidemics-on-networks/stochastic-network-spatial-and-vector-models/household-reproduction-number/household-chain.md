# Reed–Frost household chain law

For an escape probability `q ∈ [0, 1]` and a household of
`n ≥ 1` members, the law of the chain `(m₁, …, mₙ)` of generation sizes, as a list, from one
index case: `m₁ = 1` and `s₁ = n - 1`; given `mᵢ` infectives and `sᵢ` susceptibles in generation
`i`, `mᵢ₊₁` has the binomial law `Bin(sᵢ, 1 - q ^ mᵢ)` (the number of the `sᵢ` susceptibles that do
not escape, each escaping independently with probability `q ^ mᵢ`), and `sᵢ₊₁ = sᵢ - mᵢ₊₁`. (For
`n = 0` it is the point mass at the chain `[1]`.)

## Sources

- C. Fraser (2007), Methods: the discrete-generation Reed–Frost model, in which a susceptible escapes infection in a generation with probability `(Q_n) ^ m` when `m` members were infected in the previous one, from one index case (`m₁ = 1`), and Eq. (24), the probability of a chain as the product of the conditional probabilities of its successive generations, which the text calls products of binomials.
