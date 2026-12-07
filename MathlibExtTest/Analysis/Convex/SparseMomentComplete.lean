/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SparseMomentComplete

/-!
# Tests for `MathlibExt.Analysis.Convex.SparseMomentComplete`

Focused nonzero positive tests for all five public theorems plus negative boundary tests.
-/

namespace SparseMomentTest

open SparseMoment

/-- Positive test for `stepMoments_eq_momentCone_iff` at the sharp threshold `k = |A| - 1 = 2`. -/
example : stepMoments ({0, 1, 2} : Finset ℕ) 2 = momentCone ({0, 1, 2} : Finset ℕ) :=
  (stepMoments_eq_momentCone_iff ({0, 1, 2} : Finset ℕ) 2).mpr (by decide)

/-- Positive test for `stepMoments_eq_momentCone_iff` with sparse non-consecutive exponents. -/
example : stepMoments ({1, 3, 7} : Finset ℕ) 2 = momentCone ({1, 3, 7} : Finset ℕ) :=
  (stepMoments_eq_momentCone_iff ({1, 3, 7} : Finset ℕ) 2).mpr (by decide)

/-- Negative boundary test: `k = |A| - 2 = 1` strictly fails to fill `momentCone {0, 1, 2}`. -/
example : stepMoments ({0, 1, 2} : Finset ℕ) 1 ≠ momentCone ({0, 1, 2} : Finset ℕ) := by
  intro h
  have hle := (stepMoments_eq_momentCone_iff ({0, 1, 2} : Finset ℕ) 1).mp h
  norm_num at hle

/-- Positive test for `properFace_isSimplicial` on a concrete proper face (`⊥ ≠ ⊤`). -/
example : (⊥ : (momentPointedCone ({0, 1, 2} : Finset ℕ)).Face).toPointedCone.IsSimplicial := by
  refine properFace_isSimplicial ({0, 1, 2} : Finset ℕ) ⊥ ?_
  intro hbot
  have h1 : (fun a : ({0, 1, 2} : Finset ℕ) => (1 : ℝ) ^ (a : ℕ)) ∈
      momentCone ({0, 1, 2} : Finset ℕ) :=
    monomial_mem_momentCone ({0, 1, 2} : Finset ℕ) ⟨zero_le_one, le_rfl⟩
  have hmem : (fun a : ({0, 1, 2} : Finset ℕ) => (1 : ℝ) ^ (a : ℕ)) ∈
      (⊥ : (momentPointedCone ({0, 1, 2} : Finset ℕ)).Face).toPointedCone := by
    rw [hbot]; exact h1
  have h0 : (fun a : ({0, 1, 2} : Finset ℕ) => (1 : ℝ) ^ (a : ℕ)) ∈
      ((momentPointedCone ({0, 1, 2} : Finset ℕ)).lineal : PointedCone ℝ _) := by
    rw [← PointedCone.Face.lineal_eq_bot]; exact hmem
  have hneg : -(fun a : ({0, 1, 2} : Finset ℕ) => (1 : ℝ) ^ (a : ℕ)) ∈
      momentCone ({0, 1, 2} : Finset ℕ) := h0.2
  have hnn : 0 ≤ (-(fun a : ({0, 1, 2} : Finset ℕ) => (1 : ℝ) ^ (a : ℕ))) ⟨0, by decide⟩ := by
    have hc : IsClosed {w : ({0, 1, 2} : Finset ℕ) → ℝ | 0 ≤ w ⟨0, by decide⟩} :=
      isClosed_le continuous_const (continuous_apply _)
    refine closure_minimal ?_ hc hneg
    rintro w ⟨μ, hw⟩
    change 0 ≤ w ⟨0, by decide⟩
    rw [(hw ⟨0, by decide⟩).2]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun x hx => pow_nonneg hx.1 _)
  norm_num at hnn

/-- Positive test for `monotoneStepMoments_eq_monotoneMoments_iff` (decreasing, `k = 2`). -/
example :
    monotoneStepMoments ({0, 1, 2, 3} : Finset ℕ) 2 .decreasing =
      monotoneMoments ({0, 1, 2, 3} : Finset ℕ) .decreasing :=
  (monotoneStepMoments_eq_monotoneMoments_iff ({0, 1, 2, 3} : Finset ℕ) 2 .decreasing).mpr
    (by decide)

/-- Positive test for `monotoneStepMoments_eq_monotoneMoments_iff` (increasing, `k = 2`). -/
example :
    monotoneStepMoments ({0, 1, 2, 3} : Finset ℕ) 2 .increasing =
      monotoneMoments ({0, 1, 2, 3} : Finset ℕ) .increasing :=
  (monotoneStepMoments_eq_monotoneMoments_iff ({0, 1, 2, 3} : Finset ℕ) 2 .increasing).mpr
    (by decide)

/-- Negative boundary test: `k = 1 < ⌊4/2⌋` fails for decreasing monotone step moments. -/
example :
    monotoneStepMoments ({0, 1, 2, 3} : Finset ℕ) 1 .decreasing ≠
      monotoneMoments ({0, 1, 2, 3} : Finset ℕ) .decreasing := by
  intro h
  have hle := (monotoneStepMoments_eq_monotoneMoments_iff ({0, 1, 2, 3} : Finset ℕ) 1
    .decreasing).mp h
  norm_num at hle

/-- Negative boundary test: `k = 0 < ⌊2/2⌋` fails for increasing monotone step moments. -/
example :
    monotoneStepMoments ({0, 1} : Finset ℕ) 0 .increasing ≠
      monotoneMoments ({0, 1} : Finset ℕ) .increasing := by
  intro h
  have hle := (monotoneStepMoments_eq_monotoneMoments_iff ({0, 1} : Finset ℕ) 0 .increasing).mp h
  norm_num at hle

/-- Positive test for `consecutiveMomentCone_eq_psd` at `d = 2` on the point mass at `1/2`. -/
example : hausdorffPSD 2 (fun a : Finset.Iic 2 => ((1 : ℝ) / 2) ^ (a : ℕ)) := by
  have hmem : (fun a : Finset.Iic 2 => ((1 : ℝ) / 2) ^ (a : ℕ)) ∈ momentCone (Finset.Iic 2) :=
    monomial_mem_momentCone (Finset.Iic 2) ⟨by norm_num, by norm_num⟩
  rwa [consecutiveMomentCone_eq_psd 2] at hmem

/-- Positive test for `image_consecutiveMomentCone` with `dir = none`, `some .decreasing`,
and `some .increasing` on the sparse exponent set `{0, 2}`. -/
example :
    momentProjection ({0, 2} : Finset ℕ) ⟨0, by decide⟩ none ''
        momentCone (Finset.Iic (({0, 2} : Finset ℕ).max' ⟨0, by decide⟩)) =
      momentCone ({0, 2} : Finset ℕ) :=
  image_consecutiveMomentCone ({0, 2} : Finset ℕ) ⟨0, by decide⟩ none

example :
    momentProjection ({0, 2} : Finset ℕ) ⟨0, by decide⟩ (some .decreasing) ''
        momentCone (Finset.Iic (({0, 2} : Finset ℕ).max' ⟨0, by decide⟩)) =
      monotoneMoments ({0, 2} : Finset ℕ) .decreasing :=
  image_consecutiveMomentCone ({0, 2} : Finset ℕ) ⟨0, by decide⟩ (some .decreasing)

example :
    momentProjection ({0, 2} : Finset ℕ) ⟨0, by decide⟩ (some .increasing) ''
        momentCone (Finset.Iic (({0, 2} : Finset ℕ).max' ⟨0, by decide⟩)) =
      monotoneMoments ({0, 2} : Finset ℕ) .increasing :=
  image_consecutiveMomentCone ({0, 2} : Finset ℕ) ⟨0, by decide⟩ (some .increasing)

end SparseMomentTest
