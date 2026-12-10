# Maximum expected gain estimator

Let `ι` be a finite index type, let `π` assign a real
weight `π(θ)` to each binary vector `θ : ι → Bool`, let `G(θ, y)` be a real gain for predicting `y`
when the truth is `θ`, and let `𝒴` be a set of binary vectors, the admissible predictions. A binary
vector `y` is a maximum expected gain estimator if `y ∈ 𝒴` and `y` maximizes the weighted gain
`z ↦ ∑_θ π(θ) G(θ, z)` over `𝒴`: `∑_θ π(θ) G(θ, z) ≤ ∑_θ π(θ) G(θ, y)` for every `z ∈ 𝒴`. When
`π` is a probability distribution (nonnegative weights with total weight `1`), such as a posterior
distribution `p(θ | D)`, the weighted gain is the expected gain `E_{θ ∼ π}[G(θ, z)]`. The
definition does not require the maximizer to be unique.

The source's version: Hamada et al. take a probability distribution `p(θ | D)` on `𝒴` and a gain
`G : 𝒴 × 𝒴 → ℝ⁺`, and maximize `∫ G(θ, y) p(θ | D) dθ` over `y ∈ 𝒴` (Assumption 1, Definitions 2
and 3).

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6 (2011), e16450, Definition 3.
