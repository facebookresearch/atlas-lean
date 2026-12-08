# Proposition 1, exact form

For `ε` with `0 < ε < 1`, `0 < θ`, a mutation tree `T`, a
compatible order `μ`, fitnesses `F`, abundances `a` with `0 < a k` for every `k` and a node
`i ≠ 0`: start from the normal clone alone (`Pi.single 0 1` at time `0`), run the events of
`orderedEvents μ` at the mean-spacing times `eventTime θ μ` (Eqs. (2), (3) and (7)) and sample at
`samplingTime n θ`; the sampled state `y` has `y i / (y i + y (T.parent i)) =
a i / (a i + a (T.parent i))` (Eq. (9)) iff `F (T.parent i) - F i` equals
`1 / (samplingTime n θ - eventTime θ μ i) * log (ε / (1 - ε) * K * (a (T.parent i) / a i))`
with `K = (1 - ε) ^ laterBirths T μ i i / (1 - ε) ^ laterBirths T μ i (T.parent i)`; this is
Eq. (12) with the factor `K` from the births after `i`'s from `i` and from its parent.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (12) (derived: with the jumps).
