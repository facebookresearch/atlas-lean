/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import MathlibExt.AlgebraicGeometry.SemialgebraicSets
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Geometry of spectra of piecewise-constant histories

The image sets use the actual first-coalescence integral and the fixed block-count transform.
Real dimension here is the greatest number of coordinates onto which the set projects with
nonempty interior, not the dimension of its affine span. No smoothness is asserted.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–6, Theorem 8 and Appendix, Lemma 9.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS
open MeasureTheory SFSClassLength

/-- For four lineages and two epochs the normalized coalescence image is exactly
`{(2/3,2/9,1/9)} ∪ relint(conv γ₁) ∪ relint(conv γ₂)`. Here `γ₁(t) = normalize(6,2t²,t⁵)`
and `γ₂(t) = normalize(6,2(1+t+t²),1+t+⋯+t⁵)` for `0 < t < 1` (Proposition 3). -/
theorem_wanted normalized_coal_four_two : normalize '' coalSet 4 2 =
    {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)} ∪
      intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ => normalize ![6, 2 * t ^ 2, t ^ 5]) ''
        Set.Ioo 0 1)) ∪ intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ =>
          normalize ![6, 2 * (∑ j ∈ Finset.range 3, t ^ j), ∑ j ∈ Finset.range 6, t ^ j]) ''
            Set.Ioo 0 1))

/-- For four lineages and every `k ≥ 3`, the normalized coalescence image equals the
relative interior of the convex hull of `γ₃(t) = normalize(1,t²,t⁵)`, `0 < t < 1`
(Proposition 4). It is not the closed hull. -/
theorem_wanted normalized_coal_four {k : ℕ} (hk : 3 ≤ k) :
    normalize '' coalSet 4 k = intrinsicInterior ℝ (convexHull ℝ
      ((fun t : ℝ => normalize ![1, t ^ 2, t ^ 5]) '' Set.Ioo 0 1))

/-- For four lineages and two epochs, the intersection of the normalized coalescence image
with its relative frontier is exactly `{(2/3,2/9,1/9)}`, the constant-size point. -/
theorem_wanted attained_boundary_four_two :
    (normalize '' coalSet 4 2) ∩ intrinsicFrontier ℝ (normalize '' coalSet 4 2) =
      {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)}

/-- For `n ≥ 2` and `k > 0`, the coalescence image, the spectrum image and both
coordinate-sum normalized images are real semialgebraic sets: finite Boolean combinations
of polynomial sign conditions. -/
theorem_wanted images_semialgebraic {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    TauCeti.IsSemialgebraic (coalSet n k) ∧ TauCeti.IsSemialgebraic (spectrumSet n k) ∧
    TauCeti.IsSemialgebraic (normalize '' coalSet n k) ∧
    TauCeti.IsSemialgebraic (normalize '' spectrumSet n k)

/-- For `n ≥ 2` and `k > 0`, some projection of the normalized coalescence image onto `r`
distinct coordinates has nonempty interior iff `r ≤ min(2k−2,n−2)`. This is semialgebraic
dimension, zero for `k = 1` or `n = 2` (Proposition 6). -/
theorem_wanted normalized_dimension {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (r : ℕ) :
    (∃ e : Fin r ↪ Fin (n - 1),
      (interior ((fun v : Fin (n - 1) → ℝ => v ∘ e) '' (normalize '' coalSet n k))).Nonempty) ↔
      r ≤ min (2 * k - 2) (n - 2)

/-- For `n ≥ 2` and `1 ≤ k < ⌈n/2⌉`, the `k`-epoch coalescence image is a proper subset
of the `(k+1)`-epoch image (Proposition 6). -/
theorem_wanted coalSet_strict_growth {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hlt : k < (n + 1) / 2) : coalSet n k ⊂ coalSet n (k + 1)

/-- For each `n ≥ 2`, there is a least positive `κ` such that the `κ`-epoch spectrum
image contains every positive finite-epoch spectrum image, and `⌈n/2⌉ ≤ κ ≤ 2n−1`
(Theorem 8). This is attainment, not equality of closures. -/
theorem_wanted finite_epoch_saturation {n : ℕ} (hn : 2 ≤ n) :
    ∃ κ : ℕ, IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ ∧
      (n + 1) / 2 ≤ κ ∧ κ ≤ 2 * n - 1

/-- For `2 ≤ k < κ`, where `κ` is the least saturating epoch count, the spectrum image
is nonconvex (Theorem 8). No conclusion about convexity at or beyond `κ` is needed here. -/
theorem_wanted spectrum_nonconvex_before_saturation {n k κ : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hlt : k < κ) : ¬ Convex ℝ (spectrumSet n k)

/-- For `n ≥ 2` and measurable `η` positive on nonnegative times, assume locally integrable
reciprocal size and integrable pair survival `exp(−Rη(t))` on `(0,∞)`. The occupation spectrum
of `η` is attained by a piecewise-constant history with `2n−1` epochs; adjacent sizes may
agree. This is the finite-mean formulation of the remark following Theorem 8, not a density
assertion or an already proved extension of the piecewise formula. -/
theorem_wanted general_spectrum_realization {n : ℕ} (hn : 2 ≤ n) (η : ℝ → ℝ)
    (hmeas : Measurable η) (hη : Admissible η) :
    occupationSpectrum n η ∈ spectrumSet n (2 * n - 1)

/-- For `n ≥ 2`, `k ≥ 2`, the complex Zariski closure of the real image `coalSet n k`
embedded coordinatewise in complex space is `monomialJoinCone n (k−1)`: the cone over the join
of the inverse-pair-count point with the `(k−2)`-nd secant of the monomial curve (Lemma 9).
The secant uses `k−1` points; for `n = 2` the projective image is a point. -/
theorem_wanted coal_zariski_closure {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k)) =
        monomialJoinCone n (k - 1)

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
