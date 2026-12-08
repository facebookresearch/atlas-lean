# Fast switching converges to the averaged SIR epidemic

Let `α ≥ 0`, `σ ≥ 0`, `N > 0`,
`DC ∈ [0, 1]` and `βm ≤ βp`. For `k` in a type with a filter `l`, let `T k > 0` with `T k`
tending to `0` along `l`, and let `x₀ ∈ sirSimplex N`. If each `x k` solves the SIR system
(drift `sirDrift α`, input field `sirTransmission σ N`) with modulation
`fpspModulation (DC * T k) ((1 - DC) * T k) βp βm` from `x₀`, and `y` solves it with the
constant modulation `DC * βp + (1 - DC) * βm` from `x₀`, then `x k` converges to `y` uniformly
on `[0, τ]` along `l`, for every `τ`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, "Mathematical results", Comment A2 and Eq. (12), for the policy of Eq. (3).
