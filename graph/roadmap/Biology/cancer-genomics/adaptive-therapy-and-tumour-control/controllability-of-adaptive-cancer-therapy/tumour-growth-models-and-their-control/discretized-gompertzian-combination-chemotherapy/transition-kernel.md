# Binary-division mutation branching process: one-generation transition kernel

Fix
`m ∈ ℕ` resistant types and a probability vector `α = (α_(0,0), …, α_(0,m))` on the cell types
`Fin (m + 1)` (`0 ≤ α q` and `∑ q, α q = 1`). The kernel sends a vector of type counts
`x : Fin (m + 1) → ℕ` (`x 0` type-`0` cells and `x q` cells of resistant type `q ≥ 1`) to the
law of `n + 2 x - e₀ ∘ x`, where `n` has the multinomial law `Mult(x 0, α)`
(`ProbabilityTheory.multinomial`), `e₀ = Pi.single 0 1` is the first standard basis vector,
`e₀ ∘ x` is the coordinatewise product of `e₀` and `x`, and the sum and the difference are
coordinatewise in `ℕ` (truncated subtraction).

## Sources

- T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv:2111.02000 (2021), e-companion, Appendix C: the update `π(t + 1) ∼ MD(π₀(t), α_(0)) + 2 π(t) - e₀ ∘ π(t)` for the cell-type counts `π(t)`, stated before Proposition 1.
