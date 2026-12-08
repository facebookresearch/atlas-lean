# Kernel smoothing in log space

For a kernel `K : ℝ → ℝ`, a finite set `T` of indices,
positions `x : ι → ℝ` and values `y : ι → ℝ`, the smoothed value at `s` is the kernel-weighted
average of the values, with weights `K (log s - log (x i))`:
`logKernelSmooth K T x y s = (∑ i ∈ T, K (log s - log (x i)) * y i) / W`, where
`W = ∑ i ∈ T, K (log s - log (x i))`; this is Mathlib's center of mass `Finset.centerMass` of
the values with these weights (`logKernelSmooth_eq_centerMass`). Lean conventions: `log` is
`Real.log`, and the quotient is `0` when `W = 0`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space).
