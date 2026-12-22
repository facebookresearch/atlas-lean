/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.StoppedCharge

/-!
# Episode charge identity for completed episodes
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*)

/-- Actual completed-episode identity: the frozen-table increment minus
visits times centering equals the corrected internal prefix charge plus
the corrected terminal contribution. -/
theorem pathIncrement_sub_visits_eq_prefixCharge [DecidableEq S]
    (v : S → ℝ) (i : S) (c : ℝ) (k : ℕ) (s : Fin (k + 1) → S)
    (j : T) (y : ℝ) :
    pathIncrement S T v ((⟨k, s, j⟩ : Skel S T), y) i -
      (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) * c =
      prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
        (if s (Fin.last k) = i then y - v i - c else 0) := by
  classical
  have hPI : pathIncrement S T v ((⟨k, s, j⟩ : Skel S T), y) i =
      (∑ ℓ : Fin k, if s ℓ.castSucc = i then v (s ℓ.succ) - v i else 0) +
        (if s (Fin.last k) = i then y - v i else 0) := by
    simp only [pathIncrement]
  have hVC : (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) =
      (∑ ℓ : Fin k, if s ℓ.castSucc = i then (1 : ℝ) else 0) +
        (if s (Fin.last k) = i then (1 : ℝ) else 0) := by
    simp only [visitCount]
    have hcard : ((Finset.univ.filter
        fun ℓ : Fin (k + 1) => s ℓ = i).card : ℝ) =
        ∑ _ℓ : Fin (k + 1), if s _ℓ = i then (1 : ℝ) else 0 := by
      rw [← Finset.sum_boole]
    rw [hcard]
    have hsplit := Fin.sum_univ_castSucc (fun ℓ : Fin (k + 1) =>
      if s ℓ = i then (1 : ℝ) else 0)
    rw [hsplit]
  rw [hPI, hVC]
  have hdist : ((∑ ℓ : Fin k, if s ℓ.castSucc = i then (1 : ℝ) else 0) +
      (if s (Fin.last k) = i then (1 : ℝ) else 0)) * c =
      (∑ ℓ : Fin k, (if s ℓ.castSucc = i then (1 : ℝ) else 0) * c) +
        (if s (Fin.last k) = i then (1 : ℝ) else 0) * c := by
    rw [add_mul]
    congr 1
    exact Finset.sum_mul _ _ _
  rw [hdist]
  have hinter : (∑ ℓ : Fin k, if s ℓ.castSucc = i then v (s ℓ.succ) - v i else 0) -
      (∑ ℓ : Fin k, (if s ℓ.castSucc = i then (1 : ℝ) else 0) * c) =
      prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s := by
    simp only [prefixCharge]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases h : s ℓ.castSucc = i <;> simp [h]
  have hterm : (if s (Fin.last k) = i then y - v i else (0 : ℝ)) -
      (if s (Fin.last k) = i then (1 : ℝ) else 0) * c =
      (if s (Fin.last k) = i then y - v i - c else 0) := by
    by_cases h : s (Fin.last k) = i <;> simp [h]
  linarith [hinter, hterm]

/-- Pointwise measurability of the centered actual observable on episodes. -/
theorem measurable_pathIncrement_sub_visits [Countable S] [Countable T]
    (v : S → ℝ) (i : S) (c : ℝ) :
    Measurable (fun ω : Episode S T =>
      pathIncrement S T v ω i - (visitCount S T i ω.1 : ℝ) * c) := by
  classical
  have hCount : Countable (Skel S T) := by
    unfold Skel
    infer_instance
  have hSingle : MeasurableSingletonClass (Skel S T) :=
    ⟨fun _ => trivial⟩
  apply @measurable_from_prod_countable_right (Skel S T) ℝ ℝ _ _ _ hCount hSingle
    (fun ω : Episode S T => pathIncrement S T v ω i - (visitCount S T i ω.1 : ℝ) * c)
  intro sk
  obtain ⟨k, s, j⟩ := sk
  by_cases h : s (Fin.last k) = i
  · have heq : ∀ y : ℝ, pathIncrement S T v ((⟨k, s, j⟩ : Skel S T), y) i -
        (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) * c =
        (prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s -
          v i - c) + y := by
      intro y
      rw [pathIncrement_sub_visits_eq_prefixCharge S T v i c k s j y]
      rw [ite_eq_left h]
      abel
    simp only [heq]
    exact measurable_const.add measurable_id
  · have heq : ∀ y : ℝ, pathIncrement S T v ((⟨k, s, j⟩ : Skel S T), y) i -
        (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) * c =
        prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s := by
      intro y
      rw [pathIncrement_sub_visits_eq_prefixCharge S T v i c k s j y]
      simp only [ite_eq_right h, add_zero]
    simp only [heq]
    exact measurable_const

/-- Integral of the centered observable on one fixed skeleton component. -/
theorem integral_skeleton_pathIncrement_sub_visits [Countable S] [Countable T]
    [DecidableEq S]
    (v : S → ℝ) (i : S) (c : ℝ) (k : ℕ) (s : Fin (k + 1) → S)
    (j : T) (w : ℝ≥0∞) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : w ≠ 0 → Integrable (fun y : ℝ => y) ρ) :
    ∫ ω, (pathIncrement S T v ω i - (visitCount S T i ω.1 : ℝ) * c) ∂
      (w • Measure.map (fun y : ℝ => ((⟨k, s, j⟩ : Skel S T), y)) ρ) =
      w.toReal * (prefixCharge S
        (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
        (if s (Fin.last k) = i then (∫ y, y ∂ρ) - v i - c else 0)) := by
  classical
  by_cases hw : w = 0
  · simp [hw]
  · have hmeas : Measurable (fun y : ℝ => ((⟨k, s, j⟩ : Skel S T), y)) :=
      measurable_const.prodMk measurable_id
    have hSM : StronglyMeasurable (fun ω : Episode S T =>
        pathIncrement S T v ω i - (visitCount S T i ω.1 : ℝ) * c) :=
      (measurable_pathIncrement_sub_visits S T v i c).stronglyMeasurable
    rw [MeasureTheory.integral_smul_measure _ w]
    have hmap : ∫ ω, (pathIncrement S T v ω i -
        (visitCount S T i ω.1 : ℝ) * c) ∂
        Measure.map (fun y : ℝ => ((⟨k, s, j⟩ : Skel S T), y)) ρ =
        ∫ y : ℝ, (pathIncrement S T v ((⟨k, s, j⟩ : Skel S T), y) i -
          (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) * c) ∂ρ :=
      MeasureTheory.integral_map_of_stronglyMeasurable
        (μ := ρ) (φ := fun y : ℝ => ((⟨k, s, j⟩ : Skel S T), y))
        (f := fun ω : Episode S T =>
          pathIncrement S T v ω i - (visitCount S T i ω.1 : ℝ) * c)
        hmeas hSM
    rw [hmap]
    have hfun : (fun y : ℝ => pathIncrement S T v
        ((⟨k, s, j⟩ : Skel S T), y) i -
          (visitCount S T i (⟨k, s, j⟩ : Skel S T) : ℝ) * c) =
        (fun y : ℝ => prefixCharge S
          (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
          (if s (Fin.last k) = i then y - v i - c else 0)) := by
      funext y
      exact pathIncrement_sub_visits_eq_prefixCharge S T v i c k s j y
    rw [hfun]
    by_cases h : s (Fin.last k) = i
    · simp only [h, ite_true]
      have hInt_y : Integrable (fun y : ℝ => y) ρ := hint hw
      have hInt_sub : Integrable (fun y : ℝ => y - v i - c) ρ :=
        (hInt_y.sub (integrable_const _)).sub (integrable_const _)
      rw [MeasureTheory.integral_add
        (integrable_const (prefixCharge S
          (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s : ℝ)) hInt_sub]
      have hsub1 : Integrable (fun y : ℝ => y - v i) ρ := hInt_y.sub (integrable_const _)
      rw [MeasureTheory.integral_sub (f := fun y : ℝ => y - v i)
        (g := fun _ : ℝ => c) hsub1 (integrable_const c)]
      rw [MeasureTheory.integral_sub (f := fun y : ℝ => y)
        (g := fun _ : ℝ => v i) hInt_y (integrable_const _)]
      simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ,
        one_smul]
      rw [smul_eq_mul]
    · simp only [h, ite_false, add_zero]
      rw [MeasureTheory.integral_const]
      simp only [MeasureTheory.probReal_univ, one_smul]
      rw [smul_eq_mul]

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
