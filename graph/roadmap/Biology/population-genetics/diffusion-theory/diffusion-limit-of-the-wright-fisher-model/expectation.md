# Expectation

The `n`-step expectations of the Moran model with immigration and selection, with `J`
individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool:
`(S₁ⁿ f)(x)`, the `n`-th iterate of the one-step expectation operator `S₁ = step J s m p`
applied to `f` and evaluated at `x`. For `J ≥ 1`, `s > -1`, `m, p ∈ [0, 1]` and `x = i / J` with
`i ≤ J` this is `E_x[f(X_n)]` for the chain `X` started at `x`, computed with the `n`-step
transition probabilities of `transitionMatrix` (`sum_matPow_transitionMatrix_mul`).
