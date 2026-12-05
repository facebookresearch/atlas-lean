/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.FracMinHash
import Mathlib.Tactic.NormNum

/-! # Finite containment checks on small populations -/

namespace ProbabilityTheory.FracMinHashTest

open MeasureTheory FracMinHash Finset
open scoped ProbabilityTheory unitInterval

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private def hit : Finset (Fin 2) := {0}

-- One of two labels is marked. The four common masks have equal probability;
-- their ratios are 0, 1, 0 and 1/2, respectively.
private theorem mean_two : ∫ S, ratio hit S ∂setBer(Set.univ, half) = 3/8 := by
  rw [integral_ratio half hit (by decide)]
  norm_num [hit, half]

private theorem second_two : ∫ S, (ratio hit S)^2 ∂setBer(Set.univ, half) = 5/16 := by
  rw [integral_ratio_sq half hit (by decide)]
  norm_num [hit, half, reciprocalSize]

private theorem var_two : Var[ratio hit; setBer(Set.univ, half)] = 11/64 := by
  rw [variance_ratio half hit (by decide)]
  norm_num [hit, half, reciprocalSize]

private theorem linear_two :
    Var[linearized half (by norm_num [half]) hit (by decide); setBer(Set.univ, half)] = 1/8 := by
  rw [variance_linearized]; norm_num [hit, half]

private theorem not_exact_taylor :
    Var[ratio hit; setBer(Set.univ, half)] ≠
      Var[linearized half (by norm_num [half]) hit (by decide); setBer(Set.univ, half)] := by
  rw [var_two, linear_two]; norm_num

private theorem not_uncorrected_unbiased :
    (∫ S, ratio hit S ∂setBer(Set.univ, half)) ≠ (hit.card : ℝ) / 2 := by
  rw [mean_two]; norm_num [hit]

private theorem corrected_two :
    ∫ S, corrected half (by norm_num [half]) hit (by decide) S ∂setBer(Set.univ, half) = 1/2 := by
  rw [integral_corrected]; norm_num [hit]

private theorem corrected_var_two :
    Var[corrected half (by norm_num [half]) hit (by decide); setBer(Set.univ, half)] = 11/36 := by
  rw [variance_corrected, var_two]; norm_num [half]

private theorem corrected_linear_two :
    Var[fun S => linearized half (by norm_num [half]) hit (by decide) S /
      (1-(1-(half:ℝ))^Fintype.card (Fin 2)); setBer(Set.univ, half)] = 2/9 := by
  rw [variance_linearized_corrected]; norm_num [hit, half]

private theorem reciprocal_two :
    (∫ S : Set (Fin 2), (if S = ∅ then 0 else 1/(S.ncard : ℝ)) ∂setBer(Set.univ, half)) = 5/8 := by
  rw [integral_reciprocal_size]; norm_num [reciprocalSize, half]

private theorem one_label : Var[ratio (univ : Finset (Fin 1)); setBer(Set.univ, half)] = 1/4 := by
  rw [variance_ratio half _ (by decide)]; norm_num [reciprocalSize, half]

private theorem full_overlap :
    ∫ S, ratio (univ : Finset (Fin 2)) S ∂setBer(Set.univ, half) = 3/4 := by
  rw [integral_ratio half _ (by decide)]; norm_num [half]

private theorem disjoint_overlap : Var[ratio (∅ : Finset (Fin 2)); setBer(Set.univ, half)] = 0 := by
  rw [variance_ratio half _ (by decide)]; norm_num [reciprocalSize, half]

private theorem endpoint_zero : ∫ S, ratio hit S ∂setBer(Set.univ, (0 : unitInterval)) = 0 := by
  rw [integral_ratio _ _ (by decide)]; norm_num

private theorem endpoint_one : ∫ S, ratio hit S ∂setBer(Set.univ, (1 : unitInterval)) = 1/2 := by
  rw [integral_ratio _ _ (by decide)]; norm_num [hit]

private theorem empty_population (p : unitInterval) :
    (setBer((Set.univ : Set (Fin 0)), p)).real {S | S.Nonempty} = 0 := by
  rw [setBernoulli_univ_real_nonempty]; simp

private theorem empty_ratio : ratio hit ∅ = 0 := by simp [ratio]


-- A common ambient mask can retain a label outside the query. It enters the reference sketch
-- but not the numerator. Two query labels survive and only one is in the reference.
private theorem shared_mask :
    ratio (({1, 3} : Finset (Fin 4)).preimage
      (Subtype.val : ↥({0, 1, 2} : Finset (Fin 4)) → Fin 4) Subtype.val_injective.injOn)
      (Subtype.val ⁻¹' (↑({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))) = 1/2 := by
  rw [ratio_query, ← coe_inter, ← coe_inter, ← coe_inter]
  norm_num [Set.ncard_coe_finset]
  intro h
  have hm : (0 : Fin 4) ∈ ({0,1} : Set (Fin 4)) := by simp
  rw [h] at hm
  exact hm

private theorem conditional_one :
    (cond (setBer(Set.univ, half)) {S : Set (Fin 2) | S.ncard = 1}).real {(hit : Set (Fin 2))} =
      1/2 := by
  have h : 0 < (setBer((Set.univ : Set (Fin 2)), half)).real {S | S.ncard = hit.card} := by
    have hmass := map_ncard_setBernoulli_real_singleton (Set.toFinite (Set.univ : Set (Fin 2)))
      half hit.card
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)] at hmass
    rw [show {S : Set (Fin 2) | S.ncard = hit.card} = Set.ncard ⁻¹' {hit.card} from rfl, hmass]
    norm_num [hit, half, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa [hit] using cond_ncard_setBernoulli_univ_real_singleton half hit h

-- These are ordinary importing-module clients of the general random-subset API.
private theorem empty_restriction (p : unitInterval) :
    (setBer((Set.univ : Set (Fin 2)), p)).map
      (fun S => (Subtype.val : ↥(∅ : Finset (Fin 2)) → Fin 2) ⁻¹' S) =
      setBer((Set.univ : Set ↥(∅ : Finset (Fin 2))), p) :=
  map_preimage_subtype_val_setBernoulli_univ p ∅

private theorem empty_size_law (p : unitInterval) :
    (setBer((Set.univ : Set (Fin 0)), p)).map Set.ncard = Measure.dirac 0 := by
  rw [map_ncard_setBernoulli_univ]; simp [binomial_zero]

private theorem all_labels_retained :
    (∫ S : Set (Fin 3), (S.ncard : ℝ) ∂setBer(Set.univ, (1 : unitInterval))) = 3 := by
  rw [integral_ncard_setBernoulli_univ]; norm_num

private theorem no_intersection_at_zero :
    (∫ S : Set (Fin 2), ((S ∩ (hit : Set (Fin 2))).ncard : ℝ)
      ∂setBer(Set.univ, (0 : unitInterval))) = 0 := by
  rw [integral_ncard_inter_finset_setBernoulli_univ]; norm_num

end ProbabilityTheory.FracMinHashTest
