# Replicator flow with constant fitnesses

For fitnesses `F : ι → ℝ`, a time `s : ℝ` and a
state `x : ι → ℝ`, the state with entries `x k * exp (F k * s) / ∑ l, x l * exp (F l * s)`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (2) (derived).
