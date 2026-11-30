/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Algorithms.Lean.Online.KServer
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

open Cslib.Algorithms.Lean.Online.KServer
open Cslib.Algorithms.Lean.Online.KServer.RatMetric

#check Cslib.Algorithms.Lean.Online.KServer.RatMetric
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.matchDist
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.traceCost
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.kServer
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.wfStep
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.workFn
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.wfStep_le_of_cover
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.lastConfig
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.workFn_le_of_feasible
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.ofReal_min_workFn_le_optCost
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.matchDist_comm
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.matchDist_triangle
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.traceCost_le
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.exists_eq_workFn_fold
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.optCost_eq_ofReal_min_workFn
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.exists_feasible_trace_attains_optCost
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.wfStep_le_add_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.workFn_le_add_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.abs_workFn_sub_le_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.wfaMachine
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.wfa
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.strategyFeasible_wfa
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.optCost_eq_algCost_wfa_one
#check Cslib.Algorithms.Lean.Online.KServer.RatMetric.strictCompetitive_wfa_one

example : matchDist (⟨fun x y => if x = y then (0 : ℚ) else 1, by decide,
    by decide, by intro x y z; by_cases hxz : x = z
      <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all,
    by decide⟩ : RatMetric (Fin 2))
    (fun _ : Fin 1 => (0 : Fin 2))
    (fun _ : Fin 1 => (1 : Fin 2)) = 1 := by
  let M : RatMetric (Fin 2) := (⟨fun x y => if x = y then (0 : ℚ) else 1,
    by decide, by decide, by intro x y z; by_cases hxz : x = z
      <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all,
    by decide⟩ : RatMetric (Fin 2))
  let A : Fin 1 → Fin 2 := fun _ => (0 : Fin 2)
  let B : Fin 1 → Fin 2 := fun _ => (1 : Fin 2)
  have huniq : ∀ π : Equiv.Perm (Fin 1), π = 1 := by
    intro π
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  have hd : ∀ x y : Fin 2, M.d x y = (if x = y then (0 : ℚ) else 1) :=
    fun _ _ => rfl
  have hA : ∀ i, A i = (0 : Fin 2) := fun _ => rfl
  have hB : ∀ i, B i = (1 : Fin 2) := fun _ => rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsum : (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i))) = 1 := by
    simp [hd, hA, hB, h01]
  have h1 : matchDist M A B
      ≤ ∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i)) :=
    matchDist_le M _ _ 1
  have h2 : (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i)))
      ≤ matchDist M A B := by
    unfold matchDist
    apply Finset.le_inf'
    intro π _
    simp [huniq π]
  have result : matchDist M A B = 1 :=
    calc matchDist M A B
        = (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i))) :=
          le_antisymm h1 h2
      _ = 1 := hsum
  exact result

example : workFn (⟨fun x y => if x = y then (0 : ℚ) else 1, by decide,
    by decide, by intro x y z; by_cases hxz : x = z
      <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all,
    by decide⟩ : RatMetric (Fin 2))
    (fun _ : Fin 1 => (0 : Fin 2)) [(1 : Fin 2)]
    (fun _ : Fin 1 => (1 : Fin 2)) = 1 := by
  let M : RatMetric (Fin 2) := (⟨fun x y => if x = y then (0 : ℚ) else 1,
    by decide, by decide, by intro x y z; by_cases hxz : x = z
      <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all,
    by decide⟩ : RatMetric (Fin 2))
  let A : Fin 1 → Fin 2 := fun _ => (0 : Fin 2)
  let B : Fin 1 → Fin 2 := fun _ => (1 : Fin 2)
  have hd : ∀ x y : Fin 2, M.d x y = (if x = y then (0 : ℚ) else 1) :=
    fun _ _ => rfl
  have hA : ∀ i, A i = (0 : Fin 2) := fun _ => rfl
  have hB : ∀ i, B i = (1 : Fin 2) := fun _ => rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hw1 : workFn M A [(1 : Fin 2)]
      = wfStep M (1 : Fin 2) (workFn M A []) := by
    have h := workFn_append_singleton M A [] (1 : Fin 2)
    simpa using h
  have hw0 : workFn M A [] = matchDist M A := workFn_nil M A
  have hBmem : B ∈ Finset.univ.filter
      (fun Y : Fin 1 → Fin 2 => ∃ i, Y i = (1 : Fin 2)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, rfl⟩
  have hYeq : ∀ Y ∈ Finset.univ.filter
      (fun Y : Fin 1 → Fin 2 => ∃ i, Y i = (1 : Fin 2)), Y = B := by
    intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    obtain ⟨i, hi⟩ := hY
    funext j
    simp only [hB]
    rw [Subsingleton.elim j i]
    exact hi
  have hmatch1 : matchDist M A B = 1 := by
    have huniq : ∀ π : Equiv.Perm (Fin 1), π = 1 := by
      intro π
      apply Equiv.ext
      intro i
      exact Subsingleton.elim _ _
    have hsum : (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i))) = 1 := by
      simp [hd, hA, hB, h01]
    have h1 : matchDist M A B
        ≤ ∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i)) :=
      matchDist_le M _ _ 1
    have h2 : (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i)))
        ≤ matchDist M A B := by
      unfold matchDist
      apply Finset.le_inf'
      intro π _
      simp [huniq π]
    calc matchDist M A B
        = (∑ i, M.d (A i) (B ((1 : Equiv.Perm (Fin 1)) i))) :=
          le_antisymm h1 h2
      _ = 1 := hsum
  have hmatch0 : matchDist M B B = 0 := matchDist_self M B
  have hval : (matchDist M A B + matchDist M B B) = 1 := by
    simp [hmatch1, hmatch0]
  have result : workFn M A [(1 : Fin 2)] B = 1 := by
    rw [hw1, hw0]
    unfold wfStep
    apply le_antisymm
    · calc (Finset.univ.filter
            (fun Y : Fin 1 → Fin 2 => ∃ i, Y i = (1 : Fin 2))).inf' _
            (fun Y => matchDist M A Y + matchDist M Y B)
          ≤ (matchDist M A B + matchDist M B B) :=
            Finset.inf'_le _ hBmem
        _ = 1 := hval
    · calc (1 : ℚ) = (matchDist M A B + matchDist M B B) := hval.symm
        _ ≤ (Finset.univ.filter
            (fun Y : Fin 1 → Fin 2 => ∃ i, Y i = (1 : Fin 2))).inf' _
            (fun Y => matchDist M A Y + matchDist M Y B) :=
            Finset.le_inf' _ _ (fun Y hY => by simp [hYeq Y hY])
  exact result

example (M : RatMetric (Fin 2)) (w : (Fin 1 → Fin 2) → ℚ)
    (hLip : ∀ C X, w X ≤ w C + matchDist M C X) (C X : Fin 1 → Fin 2) :
    (([(1, fun _ => (1 : Fin 2))] : List (Fin 2 × (Fin 1 → Fin 2))).map
        Prod.fst).foldl (fun w r => wfStep M r w) w X
      ≤ w C + traceCost M C [(1, fun _ => (1 : Fin 2))]
        + matchDist M (lastConfig C [(1, fun _ => (1 : Fin 2))]) X :=
  workFn_le_of_feasible M
    ([(1, fun _ => (1 : Fin 2))] : List (Fin 2 × (Fin 1 → Fin 2)))
    (by decide) w C X hLip

example (M : RatMetric (Fin 2)) :
    Cslib.Algorithms.Lean.Online.CompetitiveFramework.optCost
        (kServer M (fun _ : Fin 1 => (0 : Fin 2))) [(1 : Fin 2), 0, 1]
      = ENNReal.ofReal (Cslib.Algorithms.Lean.Online.CompetitiveFramework.algCost
        (kServer M (fun _ : Fin 1 => (0 : Fin 2)))
        (wfa M (fun _ : Fin 1 => (0 : Fin 2))) [(1 : Fin 2), 0, 1]) :=
  optCost_eq_algCost_wfa_one M _ _

/-- The unit metric on two points: distinct points are at distance 1. -/
private def unitTwo : RatMetric (Fin 2) where
  d x y := if x = y then 0 else 1
  d_self x := by simp
  d_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  d_triangle x y z := by
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all
  eq_of_d_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

/-- Two servers swapping places, `(0, 1) → (1, 0)` on the unit metric: the
matching distance relabels the servers and charges 0, while the label-by-label
sum of distances is 2. -/
example : matchDist unitTwo (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 0 ∧
    ∑ i, unitTwo.d ((![0, 1] : Fin 2 → Fin 2) i) ((![1, 0] : Fin 2 → Fin 2) i) = 2 := by
  have hd : ∀ x y : Fin 2, unitTwo.d x y = if x = y then 0 else 1 := fun _ _ => rfl
  refine ⟨le_antisymm ?_ (matchDist_nonneg _ _ _), ?_⟩
  · have h := matchDist_le unitTwo (![0, 1] : Fin 2 → Fin 2) ![1, 0] (Equiv.swap 0 1)
    have hs : ∑ i, unitTwo.d ((![0, 1] : Fin 2 → Fin 2) i)
        ((![1, 0] : Fin 2 → Fin 2) (Equiv.swap 0 1 i)) = 0 := by
      norm_num [Fin.sum_univ_two, hd]
    linarith
  · norm_num [Fin.sum_univ_two, hd]

/-- The same swap as a one-step trace of the two-server problem costs 0. -/
example : traceCost unitTwo (![0, 1] : Fin 2 → Fin 2) [(1, ![1, 0])] = 0 := by
  have hd : ∀ x y : Fin 2, unitTwo.d x y = if x = y then 0 else 1 := fun _ _ => rfl
  have hm : matchDist unitTwo (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 0 := by
    refine le_antisymm ?_ (matchDist_nonneg _ _ _)
    have h := matchDist_le unitTwo (![0, 1] : Fin 2 → Fin 2) ![1, 0] (Equiv.swap 0 1)
    have hs : ∑ i, unitTwo.d ((![0, 1] : Fin 2 → Fin 2) i)
        ((![1, 0] : Fin 2 → Fin 2) (Equiv.swap 0 1 i)) = 0 := by
      norm_num [Fin.sum_univ_two, hd]
    linarith
  simp [traceCost, hm]

end CslibTest
