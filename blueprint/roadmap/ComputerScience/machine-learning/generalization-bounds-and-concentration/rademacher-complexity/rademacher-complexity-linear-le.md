# Rademacher Complexity linear le

Rademacher bound for linear predictors via chaining. Let `S` be a fixed
sample of `n` points in `d`-dimensional Euclidean space with `‖S i‖ ≤ 1` for
all `i`, and consider `z ↦ ⟪w, z⟫` with `‖w‖ ≤ 1`. For `d ≥ 1` and `n ≥ 1`,
`rademacherComplexity (sampleValues (linearPredictors d) S) ≤ 28 * √(d / n)`.
The proof chains the volumetric log-cover estimate through the entropy
integral at cutoff `min (1 / 2) √(d / n)`; `28` is the constant this route
gives, with no sharpness claim.
