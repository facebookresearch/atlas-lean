/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.IntervalEnvy
import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import Mathlib.MeasureTheory.Measure.Real

/-! # Checks of exact cuts, endpoints, ties and assignment direction -/

open Set MeasureTheory
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.IntervalEnvy
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose (unif rightHalf rightHalf_eval_zero_half)

namespace MathlibExtTest.IntervalEnvy

private theorem uniform_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif.eval a b = b - a := by
  change (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc a b) = _
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)), Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

-- Three identical uniform players: the returned cuts must be exactly 1/3 and 2/3,
-- even though the witnessing assignment permutation can be arbitrary.
example : ∃ c : Fin 4 → ℝ, StrictMono c ∧ c 0 = 0 ∧ c 1 = 1/3 ∧ c 2 = 2/3 ∧ c 3 = 1 := by
  obtain ⟨c, σ, h0, h3, hc, best⟩ :=
    exists_envyFree_interval_partition 2 (fun _ => unif)
  let len (j : Fin 3) := c j.succ - c j.castSucc
  have val (j : Fin 3) : unif.eval (c j.castSucc) (c j.succ) = len j := by
    apply uniform_eval
    · rw [← h0]; exact hc.monotone (Fin.zero_le _)
    · exact hc.monotone (Fin.castSucc_le_succ _)
    · rw [← h3]; exact hc.monotone (Fin.le_last _)
  have le (j k : Fin 3) : len j ≤ len k := by
    obtain ⟨i, rfl⟩ := σ.surjective k
    simpa only [val] using best i j
  have e1 : c 2 - c 1 = c 1 - c 0 := (le 1 0).antisymm (le 0 1)
  have e2 : c 3 - c 2 = c 1 - c 0 := (le 2 0).antisymm (le 0 2)
  change c 3 = 1 at h3
  exact ⟨c, hc, h0, by linarith, by linarith, h3⟩

-- Different preferences: if player 0 values the left half above 1/2 and player 1
-- values it below 1/2, an envy-free assignment cannot give that left interval to player 1.
example (V : Fin 2 → RWValuation) (inc : ∀ i, StrictMonoOn ((V i).eval 0) (Icc (0 : ℝ) 1))
    (h₀ : 1/2 < (V 0).eval 0 (1/2)) (h₁ : (V 1).eval 0 (1/2) < 1/2) :
    ∃ t : ℝ, t ∈ Ioo 0 1 ∧ (V 0).eval t 1 ≤ (V 0).eval 0 t ∧
      (V 1).eval 0 t ≤ (V 1).eval t 1 := by
  obtain ⟨c, σ, h0, h2, hc, best⟩ := exists_envyFree_interval_partition 1 V
  change c 2 = 1 at h2
  let t := c 1
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨h0 ▸ hc (show (0 : Fin 3) < 1 by decide),
    h2 ▸ hc (show (1 : Fin 3) < 2 by decide)⟩
  have total (i : Fin 2) : (V i).eval 0 t + (V i).eval t 1 = 1 :=
    ((V i).eval_add_eval ht.1.le ht.2.le).trans (V i).eval_zero_one
  have cases₂ : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have fix : σ 0 = 0 := by
    by_contra ne
    have swap : σ 0 = 1 := (cases₂ (σ 0)).resolve_left ne
    have other : σ 1 = 0 := (cases₂ (σ 1)).resolve_right fun e =>
      (by decide : (0 : Fin 2) ≠ 1) (σ.injective (swap.trans e.symm))
    have a := best 0 0
    have b := best 1 1
    rw [swap] at a; rw [other] at b
    change (V 0).eval (c 0) t ≤ (V 0).eval t (c 2) at a
    change (V 1).eval t (c 2) ≤ (V 1).eval (c 0) t at b
    rw [h0, h2] at a b
    rcases le_total t (1/2) with h | h
    · have := (inc 1).monotoneOn ⟨ht.1.le, ht.2.le⟩ (by constructor <;> norm_num) h
      linarith [total 1]
    · have := (inc 0).monotoneOn (by constructor <;> norm_num) ⟨ht.1.le, ht.2.le⟩ h
      linarith [total 0]
  have other : σ 1 = 1 := (cases₂ (σ 1)).resolve_left fun e =>
    (by decide : (0 : Fin 2) ≠ 1) (σ.injective (fix.trans e.symm))
  have a := best 0 1
  have b := best 1 0
  rw [fix] at a; rw [other] at b
  exact ⟨t, ht, h0 ▸ h2 ▸ a, h0 ▸ h2 ▸ b⟩

-- Two players who both attach zero value to the entire left half still admit an exact
-- partition. Its interior cut lies strictly to the right of 1/2, and both pieces are worth 1/2.
example : ∃ t ∈ Ioo (1 / 2 : ℝ) 1,
    rightHalf.eval 0 t = 1 / 2 ∧ rightHalf.eval t 1 = 1 / 2 := by
  obtain ⟨c, σ, h0, h2, hc, best⟩ := exists_envyFree_interval_partition 1 (fun _ => rightHalf)
  change c 2 = 1 at h2
  let t := c 1
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨h0 ▸ hc (show (0 : Fin 3) < 1 by decide),
    h2 ▸ hc (show (1 : Fin 3) < 2 by decide)⟩
  have same (j k : Fin 2) :=
    (best (σ.symm k) j).trans_eq (by rw [σ.apply_symm_apply])
  have eq := (same 0 1).antisymm (same 1 0)
  change rightHalf.eval (c 0) t = rightHalf.eval t (c 2) at eq
  rw [h0, h2] at eq
  have one := (rightHalf.eval_add_eval ht.1.le ht.2.le).trans rightHalf.eval_zero_one
  have left : rightHalf.eval 0 t = 1 / 2 := by linarith
  refine ⟨t, ⟨?_, ht.2⟩, left, eq ▸ left⟩
  by_contra! h
  have split := rightHalf.eval_add_eval ht.1.le h
  rw [rightHalf_eval_zero_half, left] at split
  linarith [show 0 ≤ rightHalf.eval t (1 / 2) from measureReal_nonneg]

end MathlibExtTest.IntervalEnvy
