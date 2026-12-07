# Generalized centroid estimators: linear gains, marginal form and thresholding

Let `ι` be
a finite index type and `π` a probability distribution on the binary vectors `θ : ι → Bool`
(`π(θ) ≥ 0` and `∑_θ π(θ) = 1`). Write `p_i = ∑_{θ : θ i = 1} π(θ)` for the marginal probability
of coordinate `i`, `TP`, `TN`, `FP`, `FN` for the numbers of coordinates `i` with
`(θ i, y i) = (1, 1)`, `(0, 0)`, `(0, 1)`, `(1, 0)`, and `G_γ = γ · TP + TN`. Maximum expected
gain estimators and γ-centroid estimators are taken with respect to `π`
(`IsMaximumExpectedGainEstimator`, `IsGammaCentroidEstimator`). Then for every set `𝒴` of binary
vectors:

0. the maximum expected gain estimators for the delta gain `[θ = y]` are the maximizers of `π`
   over `𝒴`; `G_1(θ, y)` is the number of coordinates `i` with `θ i = y i`, so the `1`-centroid
   estimators are the maximum expected gain estimators for that number, and they are exactly the
   minimizers over `𝒴` of the expected Hamming loss `z ↦ ∑_θ π(θ) d_H(θ, z)`;
1. for `α₁, α₂, α₃, α₄ > 0`, the maximum expected gain estimators for the gain
   `α₁ TP + α₂ TN - α₃ FP - α₄ FN` are exactly the γ-centroid estimators with
   `γ = (α₁ + α₄) / (α₂ + α₃)`;
2. for every real `γ` and every binary vector `y`, the expected gain is
   `∑_θ π(θ) G_γ(θ, y) = ∑_{i : y i = 1} ((γ + 1) p_i - 1) + ∑_i (1 - p_i)`; for `γ > 0`, the
   γ-centroid estimators are exactly the maximizers over `𝒴` of
   `y ↦ ∑_{i : y i = 1} (p_i - 1 / (γ + 1))`; and for `γ > 0`, if `𝒴` is closed under switching
   any one coordinate from `1` to `0`, every γ-centroid estimator `y` has `y i = 0` at each
   coordinate `i` with `p_i < 1 / (γ + 1)`;
3. for every family `F` of subsets of `ι` such that `π` is supported on the set `𝒴_F` of binary
   vectors with at most one coordinate equal to `1` in each member of `F` (`π(θ) = 0` for
   `θ ∉ 𝒴_F`), and every `γ` with `0 < γ ≤ 1`, the consensus estimator `ŷ`, with `ŷ i = 1` exactly
   when `p_i > 1 / (γ + 1)`, lies in `𝒴_F` and is a γ-centroid estimator over `𝒴_F`; if moreover
   no `p_i` equals `1 / (γ + 1)`, it is the only γ-centroid estimator over `𝒴_F`.

The source's version: Hamada et al. take `p(θ | D)` to be a probability distribution on `𝒴`
(Assumption 1), `γ ≥ 0` (Definition 7) and, in Corollary 1, `0 ≤ γ ≤ 1`; here items 0–2 do not
need `π` to be supported on `𝒴`, and the formula of item 2 holds for every real `γ`.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6 (2011), e16450: item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3, item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived here.
