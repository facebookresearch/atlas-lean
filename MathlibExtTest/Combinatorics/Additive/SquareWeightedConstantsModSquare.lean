/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-! # Tests for the square-weighted bounds from reduction modulo a square -/

open MetaMathlibExt

-- The reduced pair vanishes with weight 1; its lift vanishes with weight 4, not weight 1.
example : HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 4) ![1, 3] ∧
    HasConsecutiveWeightedZeroSumSubseq (squareSet 16) ![1, 3] ∧
    (1 : ZMod 16) + 3 ≠ 0 := by
  refine ⟨hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 1, by decide, fun _ => 1, ?_, ?_⟩,
    hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 1, by decide, fun _ => 4, ?_, ?_⟩,
    by decide⟩
  · have h : (1 : ZMod 4) ∈ unitSquareSet 4 :=
      mem_unitSquareSet_iff.mpr ⟨1, isUnit_one, by decide⟩
    exact fun _ _ => h
  · decide
  · have h : (4 : ZMod 16) ∈ squareSet 16 := mem_squareSet_iff.mpr ⟨by decide, 2, by decide⟩
    exact fun _ _ => h
  · decide

private theorem unitSquares_mod_four : unitSquareSet 4 = ({1} : Set (ZMod 4)) := by
  ext x
  rw [mem_unitSquareSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := (ZMod.isUnit_iff_coprime u.val 4).mp (by
      simpa only [ZMod.natCast_zmod_val] using hu)
    exact (show ∀ u : ZMod 4, Nat.Coprime u.val 4 → u ^ 2 = 1 by decide) u hu'
  · rintro rfl
    exact ⟨1, isUnit_one, by decide⟩

-- The right-hand consecutive constant is exactly 4: modulo four the only unit square is 1,
-- so the ordinary consecutive zero-sum computation applies.
private theorem unitConsecutiveModFour : weightedConsecutiveConstant 4 (unitSquareSet 4) = 4 := by
  rw [unitSquares_mod_four, weightedConsecutiveConstant_eq_iff_isLeast (by decide : 0 < 4)]
  have h := consecutive_constant_eq_card (ZMod 4)
  rw [ZMod.card] at h
  convert h using 1
  ext k
  rw [mem_weightedConsecutiveDefiningSet]
  refine and_congr_right fun _ => forall_congr' fun S => ?_
  rw [hasConsecutiveWeightedZeroSumSubseq_iff]
  constructor
  · rintro ⟨s, t, hst, a, ha, hz⟩
    refine ⟨s, t, hst, fun _ => 1, fun _ _ => by simp, ?_⟩
    simpa only [one_zsmul] using
      (Finset.sum_congr rfl fun i hi => by
        rw [Set.mem_singleton_iff.mp (ha i hi), one_mul]).symm.trans hz
  · rintro ⟨s, t, hst, a, ha, hz⟩
    refine ⟨s, t, hst, fun _ => 1, fun _ _ => by simp, ?_⟩
    simpa only [one_mul] using
      (Finset.sum_congr rfl fun i hi => by
        rw [Set.mem_singleton_iff.mp (ha i hi), one_zsmul]).symm.trans hz

-- Three ones cannot have a unit-square-weighted zero sum modulo four.
example : 4 ≤ weightedDavenport (zmodWeightReps (unitSquareSet 4)) (ZMod 4) := by
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (unitSquareSet 4))
      (List.replicate 3 (1 : ZMod 4)) := by
    by_contra h
    obtain ⟨J, hJ, a, ha, hz⟩ := not_isWeightedZeroSumFree_iff_exists_zmod_weights.mp h
    simp only [unitSquares_mod_four, Set.mem_singleton_iff] at ha
    have hsum : (J.card : ZMod 4) = 0 := by
      calc
        _ = ∑ _i ∈ J, (1 : ZMod 4) := by simp
        _ = ∑ i ∈ J, a i * (List.replicate 3 (1 : ZMod 4)).get i := by
          exact Finset.sum_congr rfl fun i hi => by
            rw [ha i hi, one_mul, List.get_eq_getElem, List.getElem_replicate]
        _ = 0 := hz
    have hpos := Finset.card_pos.mpr hJ
    have hle : J.card ≤ 3 := by simpa using J.card_le_univ
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
    exact (by omega : ¬4 ≤ J.card) (Nat.le_of_dvd hpos hdvd)
  exact Order.add_one_le_of_lt (by simpa using lt_weightedDavenport hfree)

-- Independently bound both constants at the larger modulus using the fixed weight 4.
private theorem squareBlockModSixteen (S : Fin 4 → ZMod 16) :
    HasConsecutiveWeightedZeroSumSubseq (squareSet 16) S := by
  have h := (consecutive_constant_eq_card (ZMod 4)).1
  simp only [ZMod.card, Set.mem_ofPred_eq] at h
  obtain ⟨s, t, hst, a, ha, hz⟩ := h.2 (fun i => ((S i).val : ZMod 4))
  let total := ∑ i ∈ Finset.Icc s t, (S i).val
  have hz' : (total : ZMod 4) = 0 := by
    rw [← hz]
    simp only [total, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [Set.mem_singleton_iff.mp (ha i hi), one_zsmul]
  have hscaled : ((4 * total : ℕ) : ZMod 16) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact Nat.mul_dvd_mul_left 4 ((ZMod.natCast_eq_zero_iff _ _).mp hz')
  have hweight : (4 : ZMod 16) ∈ squareSet 16 := mem_squareSet_iff.mpr ⟨by decide, 2, by decide⟩
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, fun _ => 4, fun _ _ => hweight, ?_⟩
  simpa only [total, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ZMod.natCast_zmod_val,
    Finset.mul_sum] using hscaled

example : weightedConsecutiveConstant 16 (squareSet 16) ≤ 4 := by
  have hmem := mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, squareBlockModSixteen⟩
  rcases WellFounded.has_min Nat.lt_wfRel.wf _ ⟨4, hmem⟩ with ⟨k, hk, hmin⟩
  have hleast : IsLeast (weightedConsecutiveDefiningSet 16 (squareSet 16)) k :=
    ⟨hk, fun j hj => Nat.le_of_not_gt (hmin j hj)⟩
  rw [(weightedConsecutiveConstant_eq_iff_isLeast (mem_weightedConsecutiveDefiningSet.mp hk).1).mpr
    hleast]
  exact hleast.2 hmem

example : weightedDavenport (zmodWeightReps (squareSet 16)) (ZMod 16) ≤ 4 := by
  apply weightedDavenport_le
  intro S hS
  have h := squareBlockModSixteen
  rw [← hS] at h
  obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp (h S.get)
  exact not_isWeightedZeroSumFree_iff_exists_zmod_weights.mpr
    ⟨Finset.Icc s t, ⟨s, Finset.mem_Icc.mpr ⟨le_rfl, hst⟩⟩, a, ha, hz⟩

-- The two conclusions are also available together through the public API.
example : weightedDavenport (zmodWeightReps (squareSet 16)) (ZMod 16) ≤
      weightedDavenport (zmodWeightReps (unitSquareSet 4)) (ZMod 4) ∧
    weightedConsecutiveConstant 16 (squareSet 16) ≤
      weightedConsecutiveConstant 4 (unitSquareSet 4) :=
  squareSet_constants_le_unitSquares_modSquare 2 4 (by decide) (by decide) (by decide)
