# Epidemiological Factor

The epidemiological factor of case `i`: when `α i = some j` it is
`f (t i - infection i) * generationDensity w (κ i - 1) (infection i - infection j) *
(π * (1 - π) ^ (κ i - 1))`; a case without a sampled ancestor (`α i = none`) contributes
only `f (t i - infection i)`. When `f` and `w` are delay mass functions and `π` is the sampling
probability, the three factors are the collection-delay probability, the probability of the
infection-date gap over `κ i` generations and the geometric probability of `κ i - 1` unsampled
intermediate cases.

## Sources

- T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, PLoS Comput. Biol. 10 (2014) e1003457, Methods, "Epidemiological pseudo-likelihood", Eq. (7); the `α i = none` branch follows the source's first-case term `p(t₁ | T₁^inf)` in Eq. (3).
