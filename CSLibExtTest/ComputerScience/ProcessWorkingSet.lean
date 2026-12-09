/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ProcessWorkingSet
import Mathlib.Tactic.NormNum

/-!
# Tests for the working set of a process

A concrete trace over three pages instantiates `workingSet_specification`: page 0 is
referenced at times 0 and 1, page 1 at times 1 and 3, and page 2 only at time 3. The tests
evaluate the working set and its size at time 4 with width 3, check residency and expiration
against latest-reference times, split the window `(0, 4]` into `(2, 4]` and `(0, 2]` and verify
each side against its computed pages, and check that a reference at time zero counts when the
width exceeds the observation time.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.ProcessWorkingSet

open Cslib.Algorithms.Lean.Online.Paging

open scoped NNReal

/-- A concrete trace over three pages: page 0 is referenced at times 0 and 1, page 1 at
times 1 and 3, and page 2 only at time 3. -/
def testRefs : ℝ≥0 → Set (Fin 3) := fun s =>
  {p | (s = 0 ∧ p = 0) ∨ (s = 1 ∧ (p = 0 ∨ p = 1)) ∨ (s = 3 ∧ (p = 1 ∨ p = 2))}

/-- Membership in the concrete trace unfolds to the three reference times. -/
theorem mem_testRefs_iff (u : ℝ≥0) (p : Fin 3) :
    p ∈ testRefs u ↔
      (u = 0 ∧ p = 0) ∨ (u = 1 ∧ (p = 0 ∨ p = 1)) ∨ (u = 3 ∧ (p = 1 ∨ p = 2)) :=
  Iff.rfl

/-- The ideal policy for the concrete trace keeps exactly its working set. -/
def testResident : ℝ≥0 → ℝ≥0 → Set (Fin 3) := fun t τ => workingSet testRefs t τ

/-- The concrete policy keeps exactly the working set at every instant. -/
theorem testPolicy : ∀ t τ : ℝ≥0, testResident t τ = workingSet testRefs t τ :=
  fun _ _ => rfl

/-- At time 4 with width 3 the window is `(1, 4]`: page 0's latest reference at time 1 falls
exactly on the excluded left endpoint, while pages 1 and 2 were referenced at time 3. -/
theorem test_workingSet_eq : workingSet testRefs 4 3 = {1, 2} := by
  obtain ⟨hmem, _, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  ext p
  rw [hmem]
  have c4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  have c3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  have c0 : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  rw [c4, c3]
  constructor
  · rintro ⟨s, hs, hps⟩
    rw [Set.mem_Ioc] at hs
    rw [mem_testRefs_iff] at hps
    rcases hps with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [c0] at hs
      norm_num at hs
    · rw [c1] at hs
      norm_num at hs
    · simpa using hp
  · intro hp
    have hp' : p = 1 ∨ p = 2 := by simpa using hp
    refine ⟨3, ?_, ?_⟩
    · rw [c3]
      exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
    · rw [mem_testRefs_iff]
      exact Or.inr (Or.inr ⟨rfl, hp'⟩)

/-- The working-set size at time 4 with width 3 is the extended count of `{1, 2}`. -/
theorem test_workingSetSize_eq : workingSetSize testRefs 4 3 = 2 := by
  obtain ⟨_, hsize, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  rw [hsize, test_workingSet_eq, Set.encard_insert_of_notMem (by decide),
    Set.encard_singleton]
  decide

/-- The working set at time 4 with width 3 is finite. -/
theorem test_workingSet_finite : (workingSet testRefs 4 3).Finite := by
  rw [test_workingSet_eq]
  simp

/-- For the finite working set at time 4 with width 3, the size agrees with the ordinary
count of its two pages. -/
theorem test_workingSetSize_ncard : workingSetSize testRefs 4 3 = 2 := by
  obtain ⟨_, _, hfin, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  rw [hfin 4 3 test_workingSet_finite, test_workingSet_eq,
    Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  rfl

/-- Page 2 was last referenced at time 3 among times at or before 4. -/
theorem test_latest_two :
    IsGreatest {u : ℝ≥0 | u ≤ 4 ∧ (2 : Fin 3) ∈ testRefs u} 3 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [mem_testRefs_iff]
    exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  · rintro u ⟨hut, hpu⟩
    rw [mem_testRefs_iff] at hpu
    rcases hpu with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact absurd hp (by decide)
    · rcases hp with hp | hp <;> exact absurd hp (by decide)
    · exact le_rfl

/-- Page 2 is resident at time 4 with width 3 exactly when its age is below 3. -/
theorem test_recency_two :
    (2 : Fin 3) ∈ testResident 4 3 ↔ (4 : ℝ≥0) - 3 < 3 := by
  obtain ⟨_, _, _, hrec, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  exact hrec 2 3 4 3 test_latest_two

/-- Page 2 is resident at time 4 with width 3: its age `4 - 3 = 1` is below 3. -/
theorem test_recency_two_holds : (2 : Fin 3) ∈ testResident 4 3 := by
  rw [test_recency_two]
  have hsub : ((4 : ℝ≥0) - 3 : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  rw [hsub]
  norm_num

/-- Page 0 was referenced at time 1, so its expiration below is not vacuous. -/
theorem test_zero_referenced : (0 : Fin 3) ∈ testRefs 1 := by
  rw [mem_testRefs_iff]
  exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)

/-- Page 0 was last referenced at time 1 among times at or before `1 + 3`. -/
theorem test_latest_zero :
    IsGreatest {u : ℝ≥0 | u ≤ 1 + 3 ∧ (0 : Fin 3) ∈ testRefs u} 1 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [mem_testRefs_iff]
    exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  · rintro u ⟨hut, hpu⟩
    rw [mem_testRefs_iff] at hpu
    rcases hpu with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · norm_num
    · exact le_rfl
    · rcases hp with hp | hp <;> exact absurd hp (by decide)

/-- Page 0 left memory at age 3: it is not resident at time `1 + 3` with width 3. -/
theorem test_expired_zero : (0 : Fin 3) ∉ testResident (1 + 3) 3 := by
  obtain ⟨_, _, _, _, hexp, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  exact hexp 0 1 3 test_latest_zero

/-- Splitting width `2 + 2` at time 4 divides the window `(0, 4]` into `(2, 4]` and
`(0, 2]`. -/
theorem test_decomp : workingSet testRefs 4 (2 + 2) =
    workingSet testRefs 4 2 ∪ workingSet testRefs (4 - 2) 2 := by
  obtain ⟨_, _, _, _, _, hdecomp⟩ :=
    workingSet_specification testRefs testResident testPolicy
  exact hdecomp 4 2 2 (by norm_num)

/-- At time 4 with width `2 + 2` the window is `(0, 4]`: all three pages were referenced
after time 0. -/
theorem test_window_full : workingSet testRefs 4 (2 + 2) = {0, 1, 2} := by
  obtain ⟨hmem, _, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  ext p
  rw [hmem]
  have c4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  have c22 : ((2 + 2 : ℝ≥0) : ℝ) = 4 := by rw [NNReal.coe_add]; norm_num
  have c3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  have c0 : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  rw [c4, c22]
  constructor
  · rintro ⟨s, hs, hps⟩
    rw [Set.mem_Ioc] at hs
    rw [mem_testRefs_iff] at hps
    rcases hps with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [c0] at hs
      norm_num at hs
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
  · intro hp
    have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by simpa using hp
    rcases hp' with rfl | rfl | rfl
    · refine ⟨1, ?_, ?_⟩
      · rw [c1]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · refine ⟨1, ?_, ?_⟩
      · rw [c1]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    · refine ⟨3, ?_, ?_⟩
      · rw [c3]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)

/-- At time 4 with width 2 the window is `(2, 4]`: only the references at time 3 count. -/
theorem test_window_recent : workingSet testRefs 4 2 = {1, 2} := by
  obtain ⟨hmem, _, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  ext p
  rw [hmem]
  have c4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  have c2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have c3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  have c0 : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  rw [c4, c2]
  constructor
  · rintro ⟨s, hs, hps⟩
    rw [Set.mem_Ioc] at hs
    rw [mem_testRefs_iff] at hps
    rcases hps with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [c0] at hs
      norm_num at hs
    · rw [c1] at hs
      norm_num at hs
    · simpa using hp
  · intro hp
    have hp' : p = 1 ∨ p = 2 := by simpa using hp
    refine ⟨3, ?_, ?_⟩
    · rw [c3]
      exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
    · rw [mem_testRefs_iff]
      exact Or.inr (Or.inr ⟨rfl, hp'⟩)

/-- At time `4 - 2` with width 2 the window is `(0, 2]`: only the time-1 references count. -/
theorem test_window_older : workingSet testRefs (4 - 2) 2 = {0, 1} := by
  obtain ⟨hmem, _, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  ext p
  rw [hmem]
  have h42 : ((4 - 2 : ℝ≥0) : ℝ) = 2 := by
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have c2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have c3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  have c0 : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  rw [h42, c2]
  constructor
  · rintro ⟨s, hs, hps⟩
    rw [Set.mem_Ioc] at hs
    rw [mem_testRefs_iff] at hps
    rcases hps with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [c0] at hs
      norm_num at hs
    · simpa using hp
    · rw [c3] at hs
      norm_num at hs
  · intro hp
    have hp' : p = 0 ∨ p = 1 := by simpa using hp
    rcases hp' with rfl | rfl
    · refine ⟨1, ?_, ?_⟩
      · rw [c1]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · refine ⟨1, ?_, ?_⟩
      · rw [c1]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)

/-- The two subwindows cover exactly the pages of the full window. -/
theorem test_union_exact : ({1, 2} : Set (Fin 3)) ∪ {0, 1} = {0, 1, 2} := by
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The decomposition holds on the computed windows: both subwindows are nonempty and their
union is the full window. -/
theorem test_decomp_check :
    workingSet testRefs 4 2 ∪ workingSet testRefs (4 - 2) 2 = {0, 1, 2} := by
  rw [test_window_recent, test_window_older, test_union_exact]

/-- At time 2 with width 3 the window is `(-1, 2]`: the time-zero reference counts since the
width exceeds the observation time. -/
theorem test_window_zero : workingSet testRefs 2 3 = {0, 1} := by
  obtain ⟨hmem, _, _, _, _, _⟩ :=
    workingSet_specification testRefs testResident testPolicy
  ext p
  rw [hmem]
  have c2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have c3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  have c0 : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  rw [c2, c3]
  constructor
  · rintro ⟨s, hs, hps⟩
    rw [Set.mem_Ioc] at hs
    rw [mem_testRefs_iff] at hps
    rcases hps with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · subst hp
      simp
    · simpa using hp
    · rw [c3] at hs
      norm_num at hs
  · intro hp
    have hp' : p = 0 ∨ p = 1 := by simpa using hp
    rcases hp' with rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · rw [c0]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inl ⟨rfl, rfl⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [c1]
        exact Set.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩
      · rw [mem_testRefs_iff]
        exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)

end CSLibExtTest.ComputerScience.ProcessWorkingSet
