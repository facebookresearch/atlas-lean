# Proposition 1, exact fitnesses

For `ε` with `0 < ε < 1`, `0 < θ`, a mutation tree `T`, a
compatible order `μ`, abundances `a` with `0 < a k` for every `k` and fitnesses `F` with
`F 0 = 1`: in the sampled state `y` of the normal clone alone (`Pi.single 0 1` at time `0`)
after the events of `orderedEvents μ` at the times `eventTime θ μ` and the sampling time
`samplingTime n θ`, every node `i ≠ 0` has `y i / (y i + y (T.parent i)) =
a i / (a i + a (T.parent i))` (Eq. (9)) iff `F = correctedFitness T ε θ μ a`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Proposition 1 (derived: with the jumps).
