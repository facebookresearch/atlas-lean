/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign

/-! # Soft-thresholded rank-one penalized matrix decomposition -/

@[expose] public noncomputable section

namespace WantedExt.Biology.SoftThresholdedPMDWanted

open Finset NormedSpace

/-- The sum of absolute coordinates of a finite real vector. -/
def l1Norm {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, |u i|

/-- Componentwise soft-thresholding at threshold `Δ`. -/
def softThreshold {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => Real.sign (a i) * max (|a i| - Δ) 0

open Classical in
/-- For a nonzero finite real vector `a`, let `M` be its maximum coordinate magnitude and
`m ≥ 1` the number of coordinates attaining it. At every budget `c ≥ √m`, a normalized nonzero
soft-thresholded vector globally maximizes `∑ i, u i * a i` subject to `‖u‖₂² ≤ 1` and
`‖u‖₁ ≤ c`. Its threshold is zero when the normalized input is feasible; otherwise it is
positive and exhausts the budget. The threshold ratio is nonincreasing on `[0, M)`, tends
to `√m` from the left at `M`, and never attains a smaller budget on that interval.

The Euclidean norm is `‖a‖`; the function norm `‖a.ofLp‖` is the maximum coordinate magnitude.
The tie-count condition supplies the necessary qualification to the sources' formula.
Finite dimension is explicit in `Fin n`; no uniqueness of a maximizer or threshold is claimed.

Sources: B. Cao et al., "Detection of protein complexes based on penalized matrix decomposition
in a sparse protein–protein interaction network", Molecules 23 (2018), 1460, §3.2, Theorem 1,
https://doi.org/10.3390/molecules23061460; D. M. Witten, R. Tibshirani and T. Hastie,
"A penalized matrix decomposition, with applications to sparse principal components and
canonical correlation analysis", Biostatistics 10 (2009), 515–534, Lemma 2.2 and Appendix A.2,
https://doi.org/10.1093/biostatistics/kxp008. -/
public theorem_wanted exists_softThreshold_maximizer (n : ℕ)
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ≠ 0) :
    let M : ℝ := ‖a.ofLp‖
    let m : ℕ := (univ.filter fun i => |a i| = M).card
    let ratio : ℝ → ℝ := fun Δ => l1Norm (softThreshold a Δ) / ‖softThreshold a Δ‖
    1 ≤ m ∧
      AntitoneOn ratio (Set.Ico 0 M) ∧
      Filter.Tendsto ratio (nhdsWithin M (Set.Iio M)) (nhds (Real.sqrt (m : ℝ))) ∧
      (∀ (b : ℝ), b < Real.sqrt (m : ℝ) →
        ∀ Δ ∈ Set.Ico 0 M, ratio Δ ≠ b) ∧
      (∀ (c : ℝ), Real.sqrt (m : ℝ) ≤ c →
        ∃ Δ ∈ Set.Ico 0 M, softThreshold a Δ ≠ 0 ∧
          (l1Norm (normalize a) ≤ c → Δ = 0) ∧
          (c < l1Norm (normalize a) →
            0 < Δ ∧ l1Norm (normalize (softThreshold a Δ)) = c) ∧
          let u := normalize (softThreshold a Δ)
          ‖u‖ ^ 2 ≤ 1 ∧ l1Norm u ≤ c ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ 2 ≤ 1 → l1Norm w ≤ c →
              (∑ i, w i * a i) ≤ ∑ i, u i * a i)

end WantedExt.Biology.SoftThresholdedPMDWanted
