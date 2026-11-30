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

/-- The line metric on the points `0, 1, 2`: the distance between `i` and `j` is `|i - j|`. -/
private def lineThree : RatMetric (Fin 3) where
  d x y := if x = y then 0 else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 2 else 1
  d_self x := by simp
  d_comm x y := by fin_cases x <;> fin_cases y <;> norm_num
  d_triangle x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num
  eq_of_d_eq_zero := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num

private theorem lineThree_d (x y : Fin 3) :
    lineThree.d x y = if x = y then 0 else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 2 else 1 :=
  rfl

/-- With two servers, the matching distance is the cheaper of the two ways to pair them. -/
private theorem matchDist_two {P : Type*} (M : RatMetric P) (A B : Fin 2 → P) :
    matchDist M A B
      = min (M.d (A 0) (B 0) + M.d (A 1) (B 1)) (M.d (A 0) (B 1) + M.d (A 1) (B 0)) := by
  apply le_antisymm
  · apply le_min
    · simpa [Fin.sum_univ_two] using matchDist_le M A B 1
    · simpa [Fin.sum_univ_two] using matchDist_le M A B (Equiv.swap 0 1)
  · unfold matchDist
    apply Finset.le_inf'
    intro π _
    have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rw [Fin.sum_univ_two]
    rcases key (π 0) with h0 | h0
    · have h1 : π 1 = 1 := by
        rcases key (π 1) with h1 | h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
        · exact h1
      rw [h0, h1]
      exact min_le_left _ _
    · have h1 : π 1 = 0 := by
        rcases key (π 1) with h1 | h1
        · exact h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
      rw [h0, h1]
      exact min_le_right _ _

/-- After one request `r` from `C₀`, the work value of a configuration with a server at `r` is its
matching distance from `C₀`. -/
private theorem wfStep_matchDist_of_cover {P : Type*} [Fintype P] [DecidableEq P] {k : ℕ}
    [NeZero k] (M : RatMetric P) (C₀ : Fin k → P) (r : P) (Y : Fin k → P)
    (hY : ∃ i, Y i = r) :
    wfStep M r (matchDist M C₀) Y = matchDist M C₀ Y := by
  apply le_antisymm
  · have h := wfStep_le_of_cover M r (matchDist M C₀) Y Y hY
    rw [matchDist_self M Y, add_zero] at h
    exact h
  · unfold wfStep
    apply Finset.le_inf'
    intro Z _
    exact matchDist_triangle M C₀ Z Y

/-- On the line `0, 1, 2` with two servers starting at `0` and `1` and the single request `2`,
the configurations `(0, 2)`, `(1, 2)` and `(2, 2)` have a server at the request, matching
distances 1, 2 and 3 from the start, and work values equal to those distances. -/
example : matchDist lineThree ![0, 1] ![0, 2] = 1 ∧ matchDist lineThree ![0, 1] ![1, 2] = 2 ∧
    matchDist lineThree ![0, 1] ![2, 2] = 3 ∧
    workFn lineThree ![0, 1] [2] ![0, 2] = 1 ∧ workFn lineThree ![0, 1] [2] ![1, 2] = 2 ∧
    workFn lineThree ![0, 1] [2] ![2, 2] = 3 := by
  have hw : ∀ Y : Fin 2 → Fin 3, (∃ i, Y i = 2) →
      workFn lineThree ![0, 1] [2] Y = matchDist lineThree ![0, 1] Y := by
    intro Y hY
    rw [show ([2] : List (Fin 3)) = [] ++ [2] from rfl, workFn_append_singleton, workFn_nil]
    exact wfStep_matchDist_of_cover lineThree _ 2 Y hY
  have h02 : matchDist lineThree ![0, 1] ![0, 2] = 1 := by
    norm_num [matchDist_two, lineThree_d, min_def]
  have h12 : matchDist lineThree ![0, 1] ![1, 2] = 2 := by
    norm_num [matchDist_two, lineThree_d, min_def]
  have h22 : matchDist lineThree ![0, 1] ![2, 2] = 3 := by
    norm_num [matchDist_two, lineThree_d, min_def]
  refine ⟨h02, h12, h22, ?_, ?_, ?_⟩
  · rw [hw _ ⟨1, rfl⟩, h02]
  · rw [hw _ ⟨1, rfl⟩, h12]
  · rw [hw _ ⟨1, rfl⟩, h22]

/-- The work function algorithm chooses among the configurations covering a request by its
objective. On the line `0, 1, 2` with distance `|i - j|`, two servers start at `0` and `1` and
the first request is `2`. Its first answer, read as the multiset of server positions so that
the labels of the servers do not matter, is `{0, 2}`: the covering configuration of least
matching distance from the start, ahead of `{1, 2}` and `{2, 2}`. -/
example : ({wfa lineThree ![0, 1] [2] 0, wfa lineThree ![0, 1] [2] 1} : Multiset (Fin 3))
    = {0, 2} := by
  change ({argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
      wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y + matchDist lineThree ![0, 1] Y) 0,
    argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
      wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y + matchDist lineThree ![0, 1] Y) 1} :
      Multiset (Fin 3)) = {0, 2}
  obtain ⟨hmem, hmin⟩ :
      argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
          wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y + matchDist lineThree ![0, 1] Y)
        ∈ Finset.univ.filter (fun Y : Fin 2 → Fin 3 => ∃ i, Y i = 2) ∧
      ∀ Z ∈ Finset.univ.filter (fun Y : Fin 2 → Fin 3 => ∃ i, Y i = 2),
        wfStep lineThree 2 (matchDist lineThree ![0, 1])
            (argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
              wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y
                + matchDist lineThree ![0, 1] Y))
          + matchDist lineThree ![0, 1]
            (argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
              wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y
                + matchDist lineThree ![0, 1] Y))
          ≤ wfStep lineThree 2 (matchDist lineThree ![0, 1]) Z + matchDist lineThree ![0, 1] Z :=
    Classical.choose_spec (Finset.exists_min_image
      (Finset.univ.filter fun Y : Fin 2 → Fin 3 => ∃ i, Y i = 2)
      (fun Y => wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y
        + matchDist lineThree ![0, 1] Y)
      ⟨fun _ => 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩)
  generalize argMinCover lineThree 2 (fun Y : Fin 2 → Fin 3 =>
      wfStep lineThree 2 (matchDist lineThree ![0, 1]) Y + matchDist lineThree ![0, 1] Y) = Y
    at hmem hmin ⊢
  have hcov : ∃ i, Y i = 2 := (Finset.mem_filter.mp hmem).2
  have hle := hmin ![0, 2] (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩)
  rw [wfStep_matchDist_of_cover lineThree ![0, 1] 2 Y hcov,
    wfStep_matchDist_of_cover lineThree ![0, 1] 2 ![0, 2] ⟨1, rfl⟩] at hle
  have h02 : matchDist lineThree ![0, 1] ![0, 2] = 1 := by
    norm_num [matchDist_two, lineThree_d, min_def]
  have hcost : matchDist lineThree ![0, 1] Y ≤ 1 := by linarith
  rw [matchDist_two] at hcost
  have hc : Y 0 = 2 ∨ Y 1 = 2 := Fin.exists_fin_two.mp hcov
  generalize Y 0 = a at hcost hc ⊢
  generalize Y 1 = b at hcost hc ⊢
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact Multiset.pair_comm _ _
    | (simp at hc; done)
    | norm_num [lineThree_d, min_def] at hcost

end CslibTest
