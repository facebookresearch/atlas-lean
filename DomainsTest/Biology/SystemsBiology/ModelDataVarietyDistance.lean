/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ModelDataVarietyDistance

/-! # A constant observable and a polynomial steady-state constraint -/

@[expose] public section

open Set MvPolynomial SystemsBiology SteadyStateModel

namespace ModelDataVarietyDistanceTest

noncomputable section

-- One free parameter, one state satisfying x = 0, and one constant output.
private def constantModel (a : ℝ) : SteadyStateModel 1 1 1 1 :=
  ⟨fun _ ↦ X (.inr 0), fun _ ↦ C a⟩

private def point (p x y : ℝ) : Point 1 1 1 := Sum.elim (Sum.elim (fun _ ↦ p) (fun _ ↦ x))
  (fun _ ↦ y)

private def noiseScale : Fin 1 → Ioi (0 : ℝ) := fun _ ↦ ⟨2, by norm_num⟩

example (p x y a : ℝ) : point p x y ∈ (constantModel a).modelVariety ↔ x = 0 ∧ y = a := by
  simp [modelVariety, constantModel, point]

-- Fitting observations 5 with predictions fixed at 2 and standard deviation 2 costs 9/4.
private theorem positive_score : (constantModel 2).squaredDistance noiseScale (fun _ ↦ 5) =
    ((9 / 4 : ℝ) : WithTop ℝ) := by
  let z := point 7 0 2
  have hz : z ∈ (constantModel 2).modelVariety := by simp [z, point, modelVariety, constantModel]
  have hmin : IsMinOn (fun w : Point 1 1 1 ↦ residualSq noiseScale (fun _ ↦ 5) (w ∘ Sum.inr))
      (constantModel 2).modelVariety z := by
    apply isMinOn_iff.mpr
    intro w hw
    have hobs : ∀ i : Fin 1, w (.inr i) = 2 := by simpa [constantModel] using hw.2
    simp [z, point, residualSq, hobs]
  rw [squaredDistance_eq_of_isMinOn _ _ _ hz hmin]
  norm_num [residualSq, z, point, noiseScale]

-- A polynomial model with equation 1 = 0 cannot beat a model with a positive finite score.
example : ∃ M : SteadyStateModel 1 1 1 1, M.modelVariety = ∅ ∧
    M.squaredDistance noiseScale (fun _ ↦ 5) = ⊤ ∧
    (constantModel 2).squaredDistance noiseScale (fun _ ↦ 5) <
      M.squaredDistance noiseScale (fun _ ↦ 5) := by
  let M : SteadyStateModel 1 1 1 1 := ⟨fun _ ↦ 1, fun _ ↦ C 5⟩
  have hempty : M.modelVariety = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := hz.1 (0 : Fin 1)
    simpa [M] using h
  have hinf := (M.squaredDistance_eq_top_iff noiseScale (fun _ ↦ 5)).mpr hempty
  refine ⟨M, hempty, hinf, ?_⟩
  rw [positive_score, hinf]
  exact WithTop.coe_lt_top _

-- Both models fit the same data exactly even though their constraints on the state differ.
example : ∃ M : SteadyStateModel 1 1 1 1,
    M.modelVariety ≠ (constantModel 2).modelVariety ∧
      M.squaredDistance noiseScale (fun _ ↦ 2) =
        (constantModel 2).squaredDistance noiseScale (fun _ ↦ 2) := by
  let M : SteadyStateModel 1 1 1 1 := ⟨fun _ ↦ 0, fun _ ↦ C 2⟩
  have hfree (x : ℝ) : point 0 x 2 ∈ M.modelVariety := by simp [modelVariety, M, point]
  have hfixed : point 0 0 2 ∈ (constantModel 2).modelVariety := by
    simp [modelVariety, constantModel, point]
  refine ⟨M, ?_, ?_⟩
  · intro h
    have hbad := hfree 1
    rw [h] at hbad
    simp [modelVariety, constantModel, point] at hbad
  · exact (M.squaredDistance_zero_of_inter noiseScale (b := fun _ ↦ 2) ⟨_, hfree 0, rfl⟩).trans
      ((constantModel 2).squaredDistance_zero_of_inter noiseScale (b := fun _ ↦ 2)
        ⟨_, hfixed, rfl⟩).symm

-- The real cusp x² = s³ forces s ≥ 0. With output y = s and measurement −1,
-- the origin minimizes the squared residual, but admits no normalized Lagrange multipliers.
-- This does not rule out projective Fritz John multipliers with zero objective coefficient.
private def cuspEq : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 - X 1 ^ 3

private def outputEq : MvPolynomial (Fin 3) ℝ := X 2 - X 1

example : IsMinOn (fun w : Fin 3 → ℝ ↦ (w 2 + 1) ^ 2)
    {w | eval w cuspEq = 0 ∧ eval w outputEq = 0} 0 := by
  apply isMinOn_iff.mpr
  intro w hw
  obtain ⟨hc, hy⟩ := hw
  simp [cuspEq, outputEq] at hc hy
  have hs : 0 ≤ w 1 := by
    by_contra! hn
    nlinarith [sq_nonneg (w 0), mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hn.ne)]
  change ((0 : ℝ) + 1) ^ 2 ≤ (w 2 + 1) ^ 2
  nlinarith [sq_nonneg (w 2)]

example : ¬ ∃ u v : ℝ, ∀ j : Fin 3,
    u * eval (0 : Fin 3 → ℝ) (pderiv j cuspEq) + v * eval 0 (pderiv j outputEq) +
      (if j = 2 then 1 else 0) = 0 := by
  rintro ⟨u, v, h⟩
  have h₁ := h 1
  have h₂ := h 2
  norm_num [cuspEq, outputEq, pderiv_pow, pderiv_X, Pi.single_apply] at h₁ h₂
  linarith

end

end ModelDataVarietyDistanceTest
