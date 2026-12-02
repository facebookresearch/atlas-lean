/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliWeightTwo

/-! # Tests for the sum formula for generalized poly-Bernoulli numbers of the first kind -/

namespace MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliCSumFormula

open MetaMathlibExt

private noncomputable abbrev testData : LandenData :=
  ⟨1, 0, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1⟩

-- The terms for (2) and (1, 1) contribute 4 and 5 · 6, respectively.
-- Independently of the sum formula, the two expressions on the right are both 2 · 17.
example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 3) c.blocks 0) = 34 ∧
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 = 34 ∧
      generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 17) [1, 1] 0 = 34 := by
  classical
  have huniv : (Finset.univ : Finset (Composition 2)) =
      {Composition.single 2 (by decide), Composition.ones 2} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Composition.eq_single_iff_length (by decide : 0 < 2), Composition.eq_ones_iff_length]
    have hlo := c.length_pos_of_pos (by decide)
    have hhi := c.length_le
    omega
  have hne : Composition.single 2 (by decide) ≠ Composition.ones 2 := by
    simp [Composition.eq_ones_iff_length]
  obtain ⟨h2, h11, _⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 2) (fun _ => 3)
  obtain ⟨_, _, hB⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 17) (fun _ => 2)
  obtain ⟨_, hC, _⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 2) (fun _ => 17)
  rw [huniv, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  norm_num [h2, h11, hB, hC, Composition.ones_blocks]

-- Client of the public statement at nonzero μ and distinct weights.
example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 3) c.blocks 0) =
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 ∧
    generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 =
      generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 17) [1, 1] 0 := by
  have h : (fun _ : Fin 1 => (2 : ℝ)) + (5 : ℝ) • (fun _ : Fin 1 => (3 : ℝ)) = fun _ => 17 := by
    funext i
    norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [h, List.replicate_succ, List.replicate_zero] using
    generalizedPolyBernoulliC_sum_formula testData (fun _ => 2) (fun _ => 3) 5 2 0 (by decide)

end MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliCSumFormula
