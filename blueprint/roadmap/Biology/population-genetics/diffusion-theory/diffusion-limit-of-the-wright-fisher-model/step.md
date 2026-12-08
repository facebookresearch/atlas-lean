# Step

The one-step expectation operator of the Moran model with immigration and selection, with
`J` individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool:
`(S₁ g)(x) = P₊(x) g(x + 1 / J) + P₋(x) g(x - 1 / J) + (1 - P₊(x) - P₋(x)) g(x)`, with
`P₊ = upProb s m p` and `P₋ = downProb s m p`. For `J ≥ 1`, `s > -1`, `m, p ∈ [0, 1]` and
`x ∈ I_J` (`x = i / J` with `i ≤ J`) this is the expectation `E_x[g(X_1)]` of `g` after one step
of the chain started at `x`, `∑ j, transProb J s m p i j * g (j / J)` (`sum_transProb_mul`).
