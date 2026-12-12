# The totalized update at zero residual

If `λ > 0` and `e^{-Δ} λ = 1 - e^{-Δ}`, then
`topOdds (1 - e^{-Δ}) e^{-Δ} p (p/λ) = 0` for every `p ∈ (0, U]`: the denominator vanishes and
Lean's division by zero returns `0`. This is a fact about the formula only; it does not describe
the buyer after the step in the paper's vanishing case.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, proof of Lemma 17, Case II. There the buyer's potential is exhausted and it is removed; a zero from division by zero is not that operation.
