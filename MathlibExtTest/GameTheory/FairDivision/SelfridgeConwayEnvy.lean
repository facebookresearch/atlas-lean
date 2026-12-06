/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.SelfridgeConwayEnvy
import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts
import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for envy-freeness of two-stage allocations

* **Partition, not just values.** Three empty pieces are envy-free but not proportional, and they
  are not a cake partition. Giving every agent the whole cake is envy-free and proportional, but
  not a cake partition either: the partition is a separate requirement.
* **The cutter's bound cannot be dropped from `isEnvyFree_twoStage`.** With agents `unif`, `unif`,
  `rightHalf` (cutter `0`, recipient `r = 1`, scrap cutter `j = 2`), first-stage pieces
  `(1/4, 1/2]`, `(1/2, 3/4]`, `(3/4, 1]` and second-stage pieces `[0, 1/4]`, `∅`, `∅`, every
  hypothesis holds except the cutter's bound, and the cutter envies the recipient, who holds
  `(1/2, 3/4] ∪ [0, 1/4]`.
-/

open Function MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.SelfridgeConway
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose
open MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts

namespace MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayEnvy

/-- Three empty pieces are envy-free, not proportional, and not a cake partition. -/
theorem empty_pieces (V : Fin 3 → RWValuation) :
    IsEnvyFree V (fun _ => ∅) ∧ ¬ IsProportional V (fun _ => ∅) ∧
      ¬ IsCakePartition (fun _ : Fin 3 => (∅ : Set ℝ)) := by
  refine ⟨fun _ _ => le_rfl, ?_, ?_⟩
  · intro h
    have h0 := h 0
    simp only [Fintype.card_fin, measureReal_empty] at h0
    norm_num at h0
  · rintro ⟨-, -, h⟩
    have h0 : (0 : ℝ) ∈ ⋃ _ : Fin 3, (∅ : Set ℝ) := by
      rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    simp at h0

/-- Giving every agent the whole cake is envy-free and proportional, but not a cake
partition. -/
theorem whole_cake_to_everyone (V : Fin 3 → RWValuation) :
    IsEnvyFree V (fun _ => Icc 0 1) ∧ IsProportional V (fun _ => Icc 0 1) ∧
      ¬ IsCakePartition (fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
  refine ⟨fun _ _ => le_rfl, ?_, ?_⟩
  · intro i
    rw [(V i).measureReal_Icc_zero_one, Fintype.card_fin]
    norm_num
  · rintro ⟨-, h, -⟩
    have hd : Disjoint (Icc (0 : ℝ) 1) (Icc 0 1) := h (show (0 : Fin 3) ≠ 1 by decide)
    exact disjoint_left.mp hd ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩

/-- The first-stage pieces of the counterexample. -/
noncomputable def quarters : ThreePieces :=
  ⟨false, 1 / 4, 1 / 2, 3 / 4, 1⟩

/-- The agents of the counterexample: `0` and `1` are `unif`, `2` is `rightHalf`. -/
noncomputable def agents : Fin 3 → RWValuation :=
  ![unif, unif, rightHalf]

/-- The second-stage pieces of the counterexample. -/
noncomputable def scrapsQ : Fin 3 → Set ℝ :=
  ![Icc 0 (1 / 4), ∅, ∅]

theorem quarters_isOrdered : quarters.IsOrdered := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [quarters]

theorem isCakePartition_quarters : IsCakePartition (Sum.elim quarters.piece scrapsQ) := by
  have hS0 : Disjoint (Icc (0 : ℝ) (1 / 4)) quarters.whole := disjoint_cell_Ioc true 0 (1 / 4) 1
  have hPS : ∀ m n, Disjoint (quarters.piece m) (scrapsQ n) := by
    intro m n
    fin_cases n
    · exact (hS0.mono_right (ThreePieces.piece_subset_whole quarters_isOrdered m)).symm
    · exact disjoint_empty _
    · exact disjoint_empty _
  have hSS : Pairwise (Disjoint on scrapsQ) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | exact empty_disjoint _
      | exact disjoint_empty _
  refine ⟨?_, ?_, ?_⟩
  · rintro (m | n)
    · exact ThreePieces.measurableSet_piece _ m
    · fin_cases n
      · exact measurableSet_Icc
      · exact MeasurableSet.empty
      · exact MeasurableSet.empty
  · rintro (a | a) (b | b) hab
    · exact ThreePieces.pairwise_disjoint_piece quarters_isOrdered.2.1 fun h => hab (congrArg _ h)
    · exact hPS a b
    · exact (hPS b a).symm
    · exact hSS fun h => hab (congrArg _ h)
  · rw [iUnion_sumElim, ThreePieces.iUnion_piece quarters_isOrdered]
    have hU : ⋃ n, scrapsQ n = Icc 0 (1 / 4) := by
      ext t
      simp [scrapsQ, Fin.exists_fin_succ]
    rw [hU, union_comm]
    exact Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num [quarters])

theorem unif_quarters (m : Fin 3) : unif.measure.real (quarters.piece m) = 1 / 4 := by
  rw [ThreePieces.measureReal_piece]
  fin_cases m
  · change unif.eval (1 / 4) (1 / 2) = 1 / 4
    rw [unif_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change unif.eval (1 / 2) (3 / 4) = 1 / 4
    rw [unif_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change unif.eval (3 / 4) 1 = 1 / 4
    rw [unif_eval (by norm_num) (by norm_num) le_rfl]
    norm_num

theorem rightHalf_quarters :
    rightHalf.measure.real (quarters.piece 0) = 0 ∧
      rightHalf.measure.real (quarters.piece 1) = 1 / 2 ∧
      rightHalf.measure.real (quarters.piece 2) = 1 / 2 := by
  simp only [ThreePieces.measureReal_piece]
  refine ⟨?_, ?_, ?_⟩
  · change rightHalf.eval (1 / 4) (1 / 2) = 0
    rw [rightHalf_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change rightHalf.eval (1 / 2) (3 / 4) = 1 / 2
    rw [rightHalf_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change rightHalf.eval (3 / 4) 1 = 1 / 2
    rw [rightHalf_eval (by norm_num) (by norm_num) le_rfl]
    norm_num

theorem unif_scrapsQ_zero : unif.measure.real (Icc (0 : ℝ) (1 / 4)) = 1 / 4 := by
  rw [unif.measureReal_Icc, unif_eval le_rfl (by norm_num) (by norm_num)]
  norm_num

theorem rightHalf_scrapsQ (n : Fin 3) : rightHalf.measure.real (scrapsQ n) = 0 := by
  fin_cases n
  · change rightHalf.measure.real (Icc 0 (1 / 4)) = 0
    rw [rightHalf.measureReal_Icc, rightHalf_eval le_rfl (by norm_num) (by norm_num)]
    norm_num
  · exact measureReal_empty
  · exact measureReal_empty

/-- **Failing control for the cutter's bound.** Every hypothesis of `isEnvyFree_twoStage` other
than the cutter's bound holds, the bound fails, and the allocation is not envy-free. -/
theorem cutter_bound_needed :
    (∀ i m, (agents i).measure.real (quarters.piece m) ≤
        (agents i).measure.real (quarters.piece i)) ∧
      (∀ n, (agents 1).measure.real (scrapsQ n) ≤
        (agents 1).measure.real (scrapsQ (![1, 0, 2] 1))) ∧
      (∀ n, (agents 2).measure.real (scrapsQ n) =
        (agents 2).measure.real (scrapsQ (![1, 0, 2] 2))) ∧
      (agents 0).measure.real (scrapsQ (![1, 0, 2] 2)) ≤
        (agents 0).measure.real (scrapsQ (![1, 0, 2] 0)) ∧
      ¬ ((agents 0).measure.real (quarters.piece 1) +
          (agents 0).measure.real (scrapsQ (![1, 0, 2] 1)) ≤
        (agents 0).measure.real (quarters.piece 0)) ∧
      ¬ IsEnvyFree agents fun i => quarters.piece i ∪ scrapsQ (![1, 0, 2] i) := by
  obtain ⟨r0, r1, r2⟩ := rightHalf_quarters
  have hs0 : unif.measure.real (scrapsQ 0) = 1 / 4 := unif_scrapsQ_zero
  have hs1 : ∀ V : RWValuation, V.measure.real (scrapsQ 1) = 0 := fun _ => measureReal_empty
  have hs2 : ∀ V : RWValuation, V.measure.real (scrapsQ 2) = 0 := fun _ => measureReal_empty
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m
    fin_cases i
    · change unif.measure.real _ ≤ unif.measure.real _
      rw [unif_quarters, unif_quarters]
    · change unif.measure.real _ ≤ unif.measure.real _
      rw [unif_quarters, unif_quarters]
    · change rightHalf.measure.real _ ≤ rightHalf.measure.real (quarters.piece 2)
      rw [r2]
      fin_cases m
      · change rightHalf.measure.real (quarters.piece 0) ≤ 1 / 2
        rw [r0]; norm_num
      · change rightHalf.measure.real (quarters.piece 1) ≤ 1 / 2
        rw [r1]
      · change rightHalf.measure.real (quarters.piece 2) ≤ 1 / 2
        rw [r2]
  · intro n
    change unif.measure.real _ ≤ unif.measure.real (scrapsQ 0)
    rw [hs0]
    fin_cases n
    · exact hs0.le
    · change unif.measure.real (scrapsQ 1) ≤ 1 / 4
      rw [hs1]; norm_num
    · change unif.measure.real (scrapsQ 2) ≤ 1 / 4
      rw [hs2]; norm_num
  · intro n
    change rightHalf.measure.real _ = rightHalf.measure.real _
    rw [rightHalf_scrapsQ, rightHalf_scrapsQ]
  · change unif.measure.real (scrapsQ 2) ≤ unif.measure.real (scrapsQ 1)
    rw [hs1, hs2]
  · change ¬ (unif.measure.real (quarters.piece 1) + unif.measure.real (scrapsQ 0) ≤
      unif.measure.real (quarters.piece 0))
    rw [unif_quarters, unif_quarters, hs0]
    norm_num
  · intro hE
    have h := hE 0 1
    change unif.measure.real (quarters.piece 1 ∪ scrapsQ 0) ≤
      unif.measure.real (quarters.piece 0 ∪ scrapsQ 1) at h
    have := unif.probability
    have hd : Disjoint (Sum.elim quarters.piece scrapsQ (Sum.inl 1))
        (Sum.elim quarters.piece scrapsQ (Sum.inr 0)) :=
      isCakePartition_quarters.2.1 Sum.inl_ne_inr
    rw [measureReal_union (s₁ := quarters.piece 1) (s₂ := scrapsQ 0) hd
      measurableSet_Icc, unif_quarters, hs0,
      show scrapsQ 1 = ∅ from rfl, union_empty, unif_quarters] at h
    norm_num at h

end MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayEnvy
