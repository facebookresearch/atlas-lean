/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RobustFourRowPermanent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage

namespace MathlibExtTest.LinearAlgebra.Matrix.RobustFourRowPermanent

-- The uniform specialization is a bound for the ordinary permanent at one strict exponent.
example : ∃ p : ℝ, 4 / 3 < p ∧ p < 2 ∧ ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ i j, 0 ≤ A i j) → A.permanent / 24 ≤ ∏ i, rowPowerMean p (A i) := by
  obtain ⟨p, hlo, hhi, ε, hε, h⟩ := robust_four_row_permanent
  refine ⟨p, hlo, hhi, fun A hA => ?_⟩
  rw [← Law.uniform_average_eq_permanent_div]
  exact h _ (Law.uniform_totalVariation ▸ hε) Law.uniform_uniformMarginals A hA

-- Uniform on the four cyclic shifts. Every coordinate is uniform, even though the mass of
-- the identity is 1/4 rather than 1/24.
private noncomputable def cyclic : Law where
  mass σ := ∑ k : Fin 4, if σ = Equiv.addRight k then (1 / 4 : ℝ) else 0
  mass_nonneg σ := sum_nonneg fun _ _ => by split <;> norm_num
  sum_mass := by rw [Finset.sum_comm]; simp

private lemma cyclic_marginals : cyclic.UniformMarginals := by
  apply cyclic.uniformMarginals_iff.mpr
  intro i j
  rw [Law.marginal_def]
  change (∑ σ : Equiv.Perm (Fin 4), if σ i = j then
    (∑ k : Fin 4, if σ = Equiv.addRight k then (1 / 4 : ℝ) else 0) else 0) = _
  have hd (σ : Equiv.Perm (Fin 4)) :
      (if σ i = j then ∑ k : Fin 4, if σ = Equiv.addRight k then (1 / 4 : ℝ) else 0 else 0) =
      ∑ k : Fin 4, if σ i = j then (if σ = Equiv.addRight k then (1 / 4 : ℝ) else 0) else 0 := by
    by_cases h : σ i = j <;> simp [h]
  simp_rw [hd]
  rw [Finset.sum_comm]
  have hterm (k : Fin 4) : (∑ σ : Equiv.Perm (Fin 4),
      if σ i = j then (if σ = Equiv.addRight k then (1 / 4 : ℝ) else 0) else 0) =
      if i + k = j then 1 / 4 else 0 := by
    rw [sum_eq_single (Equiv.addRight k)] <;> simp_all
  have hshift (k : Fin 4) : i + k = j ↔ k = j - i := eq_sub_iff_add_eq'.symm
  simp_rw [hterm, hshift]
  simp

private lemma cyclic_mass_one : cyclic.mass 1 = 1 / 4 := by
  have h (k : Fin 4) : (1 : Equiv.Perm (Fin 4)) = Equiv.addRight k ↔ k = 0 := by
    constructor
    · intro he; simpa using (congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) he).symm
    · rintro rfl; ext; simp
  simp [cyclic, h]

-- Move a fraction t of the uniform law to the cyclic law.
private noncomputable def mix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Law where
  mass σ := (1 - t) * Law.uniform.mass σ + t * cyclic.mass σ
  mass_nonneg σ := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (Law.uniform.mass_nonneg σ))
    (mul_nonneg ht (cyclic.mass_nonneg σ))
  sum_mass := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, Law.sum_mass, Law.sum_mass]; ring

private lemma mix_marginals {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (mix t ht ht').UniformMarginals := by
  apply (mix t ht ht').uniformMarginals_iff.mpr
  intro i j
  have he : (mix t ht ht').marginal i j =
      (1 - t) * Law.uniform.marginal i j + t * cyclic.marginal i j := by
    simp only [Law.marginal_def, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro σ _; by_cases h : σ i = j <;> simp [mix, h]
  rw [he, Law.uniform_marginal, (cyclic.uniformMarginals_iff.mp cyclic_marginals) i j]; ring

private lemma mix_tv {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (mix t ht ht').totalVariation = t * cyclic.totalVariation := by
  simp only [Law.totalVariation_def]
  have he (σ : Equiv.Perm (Fin 4)) : (mix t ht ht').mass σ - 1 / 24 =
      t * (cyclic.mass σ - 1 / 24) := by simp [mix]; ring
  simp_rw [he, abs_mul, abs_of_nonneg ht, ← mul_sum]; ring

-- There is a genuinely nonuniform law in every requested neighborhood for which the same
-- exponent bounds all matrices. The identity's mass distinguishes the mixture from uniform.
example : ∃ p : ℝ, 4 / 3 < p ∧ p < 2 ∧ ∀ η : ℝ, 0 < η → ∃ ν : Law,
    ν ≠ Law.uniform ∧ ν.UniformMarginals ∧ ν.totalVariation < η ∧
    ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ A i j) →
      ν.average A ≤ ∏ i, rowPowerMean p (A i) := by
  obtain ⟨p, hlo, hhi, ε, hε, h⟩ := robust_four_row_permanent
  refine ⟨p, hlo, hhi, fun η hη => ?_⟩
  let r := min ε η
  have hr : 0 < r := lt_min hε hη
  let t := min 1 (r / (1 + |cyclic.totalVariation|))
  have hden : 0 < 1 + |cyclic.totalVariation| := by positivity
  have ht : 0 < t := lt_min zero_lt_one (div_pos hr hden)
  have ht' : t ≤ 1 := min_le_left ..
  let ν := mix t ht.le ht'
  have hd : ν.totalVariation < r := by
    rw [show ν.totalVariation = t * cyclic.totalVariation from mix_tv ht.le ht']
    have hb : t * (1 + |cyclic.totalVariation|) ≤ r := (le_div_iff₀ hden).mp (min_le_right ..)
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self cyclic.totalVariation) ht.le]
  have hm : ν.UniformMarginals := mix_marginals ht.le ht'
  refine ⟨ν, ?_, hm, hd.trans_le (min_le_right ..), h ν (hd.trans_le (min_le_left ..)) hm⟩
  intro he
  have he' := congrArg (fun ρ : Law => ρ.mass 1) he
  change (1 - t) * Law.uniform.mass 1 + t * cyclic.mass 1 = Law.uniform.mass 1 at he'
  rw [Law.uniform_mass, cyclic_mass_one] at he'; linarith

end MathlibExtTest.LinearAlgebra.Matrix.RobustFourRowPermanent
