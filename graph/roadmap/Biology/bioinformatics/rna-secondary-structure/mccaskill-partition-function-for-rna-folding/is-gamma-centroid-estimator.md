# γ-centroid estimator

Let `ι` be a finite index type, let `π` assign a real weight `π(θ)`
to each binary vector `θ : ι → Bool`, let `γ` be a real number and let `𝒴` be a set of binary
vectors. A binary vector `y` is a γ-centroid estimator if it is a maximum expected gain estimator
(`IsMaximumExpectedGainEstimator`) for the gain
`G_γ(θ, y) = γ · TP(θ, y) + TN(θ, y) = ∑_i (γ [θ i = 1] [y i = 1] + [θ i = 0] [y i = 0])`,
where `TP(θ, y)` is the number of coordinates `i` with `θ i = y i = 1` and `TN(θ, y)` the number
with `θ i = y i = 0`: `y ∈ 𝒴` and `y` maximizes `z ↦ ∑_θ π(θ) G_γ(θ, z)` over `𝒴`. The definition
accepts every real `γ` and real weights `π`.

The source's version: Hamada et al. define the γ-centroid estimator for a fixed `γ ≥ 0` and a
probability distribution `p(θ | D)` on `𝒴` (Definition 7); the case `γ = 1` is the centroid
estimator (Definition 5).

## Remarks

For the [maximum expected gain criterion](is-maximum-expected-gain-estimator.md), the gain
assigns weight $\gamma$ to each true positive and weight $1$ to each true negative.
See the [characterization of γ-centroid estimators](gamma-centroid-characterization.md) for
linear combinations of all four confusion counts, the marginal form of the expected gain,
and the conditions under which thresholding gives a unique optimum.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6 (2011), e16450, Definitions 4, 5 and 7.
