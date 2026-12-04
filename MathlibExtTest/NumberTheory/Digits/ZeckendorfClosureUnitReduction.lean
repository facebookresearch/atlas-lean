/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction

namespace MetaMathlibExt

-- For [2, 0, 1], each (2, 0, 0) is a proper block; the second copy can shrink to (1).
private def ordinary (reduced : Bool) (i : ℕ) : ℕ :=
  if i = 3 ∧ reduced = true then 1 else if i % 3 = 0 then 2 else 0

private def ordinaryInterval (reduced : Bool) (k : ℕ) : ℕ × ℕ :=
  (3 * k, if k = 1 ∧ reduced = true then 3 else 3 * k + 2)

private theorem ordinary_mem (reduced : Bool) : ordinary reduced ∈ lStarClosure [2, 0, 1] := by
  apply mem_lStarClosure_iff.mpr
  refine Or.inl ⟨fun h => ?_, Set.range (ordinaryInterval reduced),
    isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · have h0 := congrFun h 0
    simp [ordinary] at h0
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hne : a ≠ b := fun h => hab (congrArg _ h)
    refine Set.disjoint_left.mpr fun i hi hj => ?_
    simp only [ordinaryInterval, Set.mem_Icc] at hi hj
    split_ifs at hi hj <;> omega
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = 1 ∧ reduced = true
    · obtain ⟨rfl, rfl⟩ := hk
      refine ⟨by decide, fun i hi => ?_, ?_⟩
      · have hi' : i ∈ Set.Ico 3 3 := hi
        exact (not_lt_of_ge hi'.1 hi'.2).elim
      · rw [maxLStarBlock_of_le (by decide)]
        decide
    · have hk₂ : (ordinaryInterval reduced k).2 = 3 * k + 2 := by simp [ordinaryInterval, hk]
      refine ⟨by rw [hk₂]; exact Nat.le_add_right _ _, fun i hi => ?_, ?_⟩
      · have hlo : 3 * k ≤ i := hi.1
        have hhi : i < 3 * k + 2 := by simpa only [hk₂] using hi.2
        change ordinary reduced i = maxLStarBlock [2, 0, 1] (3 * k) i
        rw [maxLStarBlock_of_le hlo]
        change ordinary reduced i = [2, 0, 1].getD ((i - 3 * k) % 3) 0
        have hfix : ¬ (i = 3 ∧ reduced = true) := by
          rintro ⟨rfl, hr⟩
          exact hk ⟨by omega, hr⟩
        unfold ordinary
        rw [ite_eq_right hfix]
        have hi' : i = 3 * k ∨ i = 3 * k + 1 := by omega
        rcases hi' with rfl | rfl
        · simp
        · have hm : (3 * k + 1) % 3 = 1 := by omega
          simp [hm, show 3 * k + 1 - 3 * k = 1 by omega]
      · rw [hk₂]
        change ordinary reduced (3 * k + 2) < maxLStarBlock [2, 0, 1] (3 * k) (3 * k + 2)
        rw [maxLStarBlock_of_le (show 3 * k ≤ 3 * k + 2 by omega)]
        change ordinary reduced (3 * k + 2) < [2, 0, 1].getD ((3 * k + 2 - 3 * k) % 3) 0
        have hm : (3 * k + 2) % 3 = 2 := by omega
        simp [ordinary, show 3 * k + 2 ≠ 3 by omega, hm, show 3 * k + 2 - 3 * k = 2 by omega]
  · intro i hi
    have hmod : i % 3 = 0 := by
      by_contra h
      apply hi
      simp [ordinary, h, show i ≠ 3 by omega]
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨ordinaryInterval reduced (i / 3), ⟨i / 3, rfl⟩, ?_⟩
    simp only [ordinaryInterval, Set.mem_Icc]
    split_ifs <;> omega

example : 1 ≤ ordinary false 3 ∧
    Function.update (ordinary false) 3 (ordinary false 3 - 1) ∈ lStarClosure [2, 0, 1] := by
  refine ⟨by decide, ?_⟩
  have hupdate : Function.update (ordinary false) 3 (ordinary false 3 - 1) = ordinary true := by
    funext i
    by_cases hi : i = 3
    · subst i
      simp [ordinary]
    · simp [ordinary, hi]
  rw [hupdate]
  exact ordinary_mem true

example : {r | 1 ≤ ordinary false r ∧
    Function.update (ordinary false) r (ordinary false r - 1) ∈
      lStarClosure [2, 0, 1]}.Infinite := by
  apply infinite_setOf_sub_single_mem_lStarClosure [2, 0, 1] (by decide) (by decide)
    (ordinary_mem false)
  rintro ⟨_, M, hM⟩
  have h := hM (3 * (M + 1)) (by omega)
  simp [ordinary] at h

-- For [2, 1, 0], lowering index 4 in (2, 1, 0, 2, 1, 0, ...) leaves the proper
-- block (2, 1, 0, 2, 0) on [0, 4], a gap at 5, and the maximal tail from 6.
private def tail (i : ℕ) : ℕ := if i % 3 = 0 then 2 else if i % 3 = 1 then 1 else 0

private theorem tail_eq_max (i : ℕ) : tail i = maxLStarBlock [2, 1, 0] 0 i := by
  rw [maxLStarBlock_of_le (Nat.zero_le i)]
  change tail i = [2, 1, 0].getD (i % 3) 0
  have h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [tail, h]

example : 1 ≤ tail 4 ∧ Function.update tail 4 (tail 4 - 1) ∈ lStarClosure [2, 1, 0] := by
  refine ⟨by decide, mem_lStarClosure_iff.mpr <| Or.inr ⟨6, {(0, 4)}, ?_, ?_, ?_⟩⟩
  · refine isLStarBlockSum_iff.mpr ⟨by simp, ?_, ?_⟩
    · intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      refine ⟨by decide, fun i hi => ?_, ?_⟩
      · have hlt : i < 4 := hi.2
        simp only [ite_eq_left (hlt.trans (by decide : 4 < 6)), Function.update_of_ne hlt.ne]
        exact tail_eq_max i
      · rw [maxLStarBlock_of_le (by decide)]
        decide
    · intro i hi
      have hlt : i < 6 := by
        by_contra h
        exact hi (ite_eq_right h)
      have hle : i ≤ 4 := by
        by_contra h
        obtain rfl : i = 5 := by omega
        exact hi (by decide)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨(0, 4), by simp, ⟨Nat.zero_le _, hle⟩⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    decide
  · intro i hi
    rw [Function.update_of_ne (show i ≠ 4 by omega), tail_eq_max,
      maxLStarBlock_of_le (Nat.zero_le i), maxLStarBlock_of_le hi]
    have hm : i % 3 = (i - 6) % 3 := by omega
    simp only [List.length_cons, List.length_nil, Nat.sub_zero, hm]

end MetaMathlibExt
