/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.Embedding
import MathlibExt.Probability.UniformRandomInjection

/-! Concrete probabilities of placing every image of a uniform injection in a target finset. -/

open scoped ENNReal

private instance : Nonempty (Fin 2 ↪ Fin 3) := ⟨Fin.castLEEmb (by decide)⟩

/-- A singleton target cannot contain the image of two distinct draws. -/
example : (PMF.uniformFintype (Fin 2 ↪ Fin 3)).toOuterMeasure {e | ∀ i, e i ∈ ({0} : Finset _)} =
    0 := by
  rw [PMF.toOuterMeasure_uniformFintype_embedding_eq_descFactorial]
  simp [Nat.descFactorial_succ]

/-- Two target points admit two ordered injections out of the six equally likely injections. -/
example : (PMF.uniformFintype (Fin 2 ↪ Fin 3)).toOuterMeasure
    {e | ∀ i, e i ∈ ({0, 1} : Finset _)} = (2 : ℝ≥0∞) / 6 := by
  rw [PMF.toOuterMeasure_uniformFintype_embedding_eq_descFactorial]
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hc]
  norm_num [Nat.descFactorial_succ]

/-- The event is certain when all ambient points are allowed. -/
example : (PMF.uniformFintype (Fin 2 ↪ Fin 3)).toOuterMeasure
    {e | ∀ i, e i ∈ (Finset.univ : Finset _)} = 1 := by
  rw [PMF.toOuterMeasure_uniformFintype_embedding_eq_descFactorial]
  norm_num [Nat.descFactorial_succ]
  exact ENNReal.div_self (by norm_num) (by simp)

/-- The common-target bound for two draws from three points uses the squared density `4/9`. -/
example : (PMF.uniformFintype (Fin 2 ↪ Fin 3)).toOuterMeasure
    {e | ∀ i, e i ∈ ({0, 1} : Finset _)} ≤ (4 : ℝ≥0∞) / 9 := by
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have bound :=
    PMF.toOuterMeasure_uniformFintype_embedding_le_pow (T := Fin 2) ({0, 1} : Finset (Fin 3))
  rw [hc] at bound
  have hpow : ((2 : ℝ≥0∞) / 3) ^ 2 = (4 : ℝ≥0∞) / 9 := by
    simp only [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
    norm_num
  rw [← hpow]
  exact bound

/-- With zero draws into the empty target, both the event probability and the bound are one. -/
example : (PMF.uniformFintype (Fin 0 ↪ Fin 3)).toOuterMeasure
      {e | ∀ i, e i ∈ (∅ : Finset _)} = 1 ∧
    (PMF.uniformFintype (Fin 0 ↪ Fin 3)).toOuterMeasure {e | ∀ i, e i ∈ (∅ : Finset _)} ≤ 1 := by
  have hpow : (((∅ : Finset (Fin 3)).card : ℝ≥0∞) /
      (Fintype.card (Fin 3) : ℝ≥0∞)) ^ Fintype.card (Fin 0) = 1 := by simp
  have bound := PMF.toOuterMeasure_uniformFintype_embedding_le_pow (T := Fin 0) (∅ : Finset (Fin 3))
  rw [hpow] at bound
  refine ⟨?_, bound⟩
  rw [PMF.toOuterMeasure_uniformFintype_embedding_eq_descFactorial]
  simp

/-- The theorem also applies with an empty ambient type, where the exponent is zero. -/
example : (PMF.uniformFintype (Fin 0 ↪ Fin 0)).toOuterMeasure
    {e | ∀ i, e i ∈ (∅ : Finset _)} ≤ 1 := by
  simpa only [Fintype.card_eq_zero, pow_zero] using
    PMF.toOuterMeasure_uniformFintype_embedding_le_pow (T := Fin 0) (∅ : Finset (Fin 0))
