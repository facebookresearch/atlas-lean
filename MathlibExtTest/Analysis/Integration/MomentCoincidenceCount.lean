/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.MomentCoincidenceCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set MeasureTheory intervalIntegral

-- Lebl I, v6.3, §5.2, Exercise 5.2.7, p. 198: equality of the unweighted integrals forces
-- a coincidence in the closed interval. Here the point comes from its interior.
example {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : (∫ x in a..b, f x) = ∫ x in a..b, g x) :
    ∃ x ∈ Icc a b, f x = g x := by
  obtain ⟨z, _, hz⟩ := exists_strictMono_coincidences_of_moments hab 1 hf hg (by
    intro k hk; have : k = 0 := by omega
    simpa [this] using h)
  exact ⟨z 0, Ioo_subset_Icc_self (hz 0).1, (hz 0).2⟩

-- The lower bound two is sharp: x² and 1/3 on [−1,1] agree in moments zero and one, but
-- a third distinct coincidence is impossible.
example : (∃ z : Fin 2 → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo (-1 : ℝ) 1 ∧ z i ^ 2 = 1 / 3) ∧
    ¬ ∃ z : Fin 3 → ℝ, StrictMono z ∧ ∀ i, z i ^ 2 = 1 / 3 := by
  constructor
  · apply exists_strictMono_coincidences_of_moments (by norm_num) 2
      (f := fun t : ℝ => t ^ 2) (g := fun _ => 1 / 3) (continuous_pow 2).continuousOn
      continuousOn_const
    intro k hk
    interval_cases k
    · simp only [pow_zero, mul_one]; rw [integral_pow, intervalIntegral.integral_const]; norm_num
    · simp only [pow_one, ← pow_succ]
      rw [intervalIntegral.integral_const_mul (1 / 3 : ℝ) (fun t : ℝ => t), integral_id,
        integral_pow]
      norm_num
  · rintro ⟨z, hz, he⟩
    have h₁ := hz (by decide : (0 : Fin 3) < 1)
    have h₂ := hz (by decide : (1 : Fin 3) < 2)
    have hsum (i j : Fin 3) (hlt : z i < z j) : z i + z j = 0 := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ((he i).trans (he j).symm)) with h | h <;> linarith
    linarith [hsum 0 1 h₁, hsum 1 2 h₂]

-- Matching a positive-degree moment alone is insufficient: the odd weight integrates the
-- constant difference to zero on a symmetric interval, with no coincidence anywhere.
example : (∫ x in (-1 : ℝ)..1, (1 : ℝ) * x) = (∫ x in (-1 : ℝ)..1, (0 : ℝ) * x) ∧
    ¬ ∃ x ∈ Ioo (-1 : ℝ) 1, (fun _ : ℝ => (1 : ℝ)) x = (fun _ => 0) x := by
  norm_num [integral_id]
