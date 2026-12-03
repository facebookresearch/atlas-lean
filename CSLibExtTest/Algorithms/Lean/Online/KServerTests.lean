/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Algorithms.Lean.Online.KServer
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

open Cslib.Algorithms.Lean.Online.KServer
open Cslib.Algorithms.Lean.Online.CompetitiveFramework

#check Cslib.Algorithms.Lean.Online.KServer.UniformFin
#check Cslib.Algorithms.Lean.Online.KServer.UniformFin.dist_eq
#check Cslib.Algorithms.Lean.Online.KServer.matchDist
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_le
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_nonneg
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_self
#check Cslib.Algorithms.Lean.Online.KServer.traceCost
#check Cslib.Algorithms.Lean.Online.KServer.traceCost_nonneg
#check Cslib.Algorithms.Lean.Online.KServer.kServer
#check Cslib.Algorithms.Lean.Online.KServer.wfStep
#check Cslib.Algorithms.Lean.Online.KServer.workFn
#check Cslib.Algorithms.Lean.Online.KServer.workFn_nil
#check Cslib.Algorithms.Lean.Online.KServer.workFn_append_singleton
#check Cslib.Algorithms.Lean.Online.KServer.wfStep_le_of_cover
#check Cslib.Algorithms.Lean.Online.KServer.lastConfig
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_lastConfig_le_traceCost
#check Cslib.Algorithms.Lean.Online.KServer.workFn_le_of_feasible
#check Cslib.Algorithms.Lean.Online.KServer.ofReal_min_workFn_le_optCost
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_comm
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_triangle
#check Cslib.Algorithms.Lean.Online.KServer.traceCost_le
#check Cslib.Algorithms.Lean.Online.KServer.exists_eq_workFn_fold
#check Cslib.Algorithms.Lean.Online.KServer.optCost_eq_ofReal_min_workFn
#check Cslib.Algorithms.Lean.Online.KServer.exists_feasible_trace_attains_optCost
#check Cslib.Algorithms.Lean.Online.KServer.wfStep_le_add_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.workFn_le_add_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.abs_workFn_sub_le_matchDist
#check Cslib.Algorithms.Lean.Online.KServer.argMinCover
#check Cslib.Algorithms.Lean.Online.KServer.wfaMachine
#check Cslib.Algorithms.Lean.Online.KServer.wfa
#check Cslib.Algorithms.Lean.Online.KServer.strategyFeasible_wfa
#check Cslib.Algorithms.Lean.Online.KServer.optCost_eq_algCost_one
#check Cslib.Algorithms.Lean.Online.KServer.strictCompetitive_one
#check Cslib.Algorithms.Lean.Online.KServer.optCost_eq_algCost_wfa_one
#check Cslib.Algorithms.Lean.Online.KServer.strictCompetitive_wfa_one

/-- With one server, the matching distance is the distance of the single server. -/
private theorem matchDist_fin_one {P : Type*} [MetricSpace P] (A B : Fin 1 → P) :
    matchDist A B = dist (A 0) (B 0) := by
  apply le_antisymm
  · simpa [Fin.sum_univ_one] using matchDist_le A B 1
  · unfold matchDist
    apply Finset.le_inf'
    intro π _
    have hπ : π = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    simp [hπ]

/-- After one request `r` from `C₀`, the work value of a configuration with a server at `r` is its
matching distance from `C₀`. -/
private theorem wfStep_matchDist_of_cover {P : Type*} [MetricSpace P] [Fintype P] [DecidableEq P]
    {k : ℕ} [NeZero k] (C₀ : Fin k → P) (r : P) (Y : Fin k → P) (hY : ∃ i, Y i = r) :
    wfStep r (matchDist C₀) Y = matchDist C₀ Y := by
  apply le_antisymm
  · have h := wfStep_le_of_cover r (matchDist C₀) Y Y hY
    rw [matchDist_self Y, add_zero] at h
    exact h
  · unfold wfStep
    apply Finset.le_inf'
    intro Z _
    exact matchDist_triangle C₀ Z Y

/-- The points `0` and `1` of the two-point uniform metric are distinct. -/
private theorem uniformTwo_zero_ne_one : (0 : UniformFin 2) ≠ 1 := by decide

/-- On the two-point uniform metric, moving one server from 0 to 1 costs 1. -/
example : matchDist (fun _ : Fin 1 => (0 : UniformFin 2)) (fun _ => 1) = 1 := by
  rw [matchDist_fin_one, UniformFin.dist_eq]
  simp [uniformTwo_zero_ne_one]

/-- On the two-point uniform metric with one server starting at 0, after the request 1 the
work value of the configuration at 1 is 1. -/
example : workFn (fun _ : Fin 1 => (0 : UniformFin 2)) [1] (fun _ => 1) = 1 := by
  rw [show ([1] : List (UniformFin 2)) = [] ++ [1] from rfl, workFn_append_singleton, workFn_nil,
    wfStep_matchDist_of_cover _ 1 _ ⟨0, rfl⟩, matchDist_fin_one, UniformFin.dist_eq]
  simp [uniformTwo_zero_ne_one]

/-- `workFn_le_of_feasible` on a one-step feasible trace of the two-point uniform metric. -/
example (w : (Fin 1 → UniformFin 2) → ℝ) (hLip : ∀ C X, w X ≤ w C + matchDist C X)
    (C X : Fin 1 → UniformFin 2) :
    (([(1, fun _ => 1)] : List (UniformFin 2 × (Fin 1 → UniformFin 2))).map
        Prod.fst).foldl (fun w r => wfStep r w) w X
      ≤ w C + traceCost C [(1, fun _ => 1)]
        + matchDist (lastConfig C [(1, fun _ => 1)]) X :=
  workFn_le_of_feasible
    ([(1, fun _ => 1)] : List (UniformFin 2 × (Fin 1 → UniformFin 2)))
    (by decide) w C X hLip

/-- With one server on the two-point uniform metric, the work function algorithm costs the
offline optimum on the request list `[1, 0, 1]`. -/
example :
    optCost (kServer (fun _ : Fin 1 => (0 : UniformFin 2))) [1, 0, 1]
      = ENNReal.ofReal (algCost (kServer (fun _ : Fin 1 => (0 : UniformFin 2)))
        (wfa (fun _ : Fin 1 => (0 : UniformFin 2))) [1, 0, 1]) :=
  optCost_eq_algCost_wfa_one _ _

/-- Two servers swapping places, `(0, 1) → (1, 0)` on the two-point uniform metric: the
matching distance relabels the servers and charges 0, while the label-by-label sum of
distances is 2. -/
example : matchDist (![0, 1] : Fin 2 → UniformFin 2) ![1, 0] = 0 ∧
    ∑ i, dist ((![0, 1] : Fin 2 → UniformFin 2) i) ((![1, 0] : Fin 2 → UniformFin 2) i) = 2 := by
  refine ⟨le_antisymm ?_ (matchDist_nonneg _ _), ?_⟩
  · have h := matchDist_le (![0, 1] : Fin 2 → UniformFin 2) ![1, 0] (Equiv.swap 0 1)
    have hs : ∑ i, dist ((![0, 1] : Fin 2 → UniformFin 2) i)
        ((![1, 0] : Fin 2 → UniformFin 2) (Equiv.swap 0 1 i)) = 0 := by
      simp [Fin.sum_univ_two, UniformFin.dist_eq]
    linarith
  · simp [Fin.sum_univ_two, UniformFin.dist_eq, uniformTwo_zero_ne_one,
      uniformTwo_zero_ne_one.symm]
    norm_num

/-- The same swap as a one-step trace of the two-server problem costs 0. -/
example : traceCost (![0, 1] : Fin 2 → UniformFin 2) [(1, ![1, 0])] = 0 := by
  have hm : matchDist (![0, 1] : Fin 2 → UniformFin 2) ![1, 0] = 0 := by
    refine le_antisymm ?_ (matchDist_nonneg _ _)
    have h := matchDist_le (![0, 1] : Fin 2 → UniformFin 2) ![1, 0] (Equiv.swap 0 1)
    have hs : ∑ i, dist ((![0, 1] : Fin 2 → UniformFin 2) i)
        ((![1, 0] : Fin 2 → UniformFin 2) (Equiv.swap 0 1 i)) = 0 := by
      simp [Fin.sum_univ_two, UniformFin.dist_eq]
    linarith
  simp [traceCost, hm]

/-- The points `0, 1, 2` of a line, as a type of their own. -/
private def LineThree : Type := Fin 3

private instance : DecidableEq LineThree := inferInstanceAs (DecidableEq (Fin 3))

private instance : Fintype LineThree := inferInstanceAs (Fintype (Fin 3))

private instance {i : ℕ} : OfNat LineThree i := inferInstanceAs (OfNat (Fin 3) i)

/-- The distance `|i - j|` between the points `i` and `j` of the line, as a natural number. -/
private def lineGap (x y : Fin 3) : ℕ := max x.val y.val - min x.val y.val

private theorem lineGap_triangle : ∀ x y z : Fin 3, lineGap x z ≤ lineGap x y + lineGap y z := by
  decide

private theorem eq_of_lineGap_eq_zero : ∀ x y : Fin 3, lineGap x y = 0 → x = y := by decide

/-- The line metric on `0, 1, 2`: the distance between `i` and `j` is `|i - j|`. -/
private noncomputable instance : MetricSpace LineThree where
  dist x y := (lineGap x y : ℝ)
  dist_self x := by simp [lineGap]
  dist_comm x y := by simp [lineGap, max_comm, min_comm]
  dist_triangle x y z := by exact_mod_cast lineGap_triangle x y z
  eq_of_dist_eq_zero := by
    intro x y h
    exact eq_of_lineGap_eq_zero x y (by exact_mod_cast h)

private theorem lineThree_dist (x y : LineThree) : dist x y = (lineGap x y : ℝ) := rfl

/-- With two servers, the matching distance is the cheaper of the two ways to pair them. -/
private theorem matchDist_two {P : Type*} [MetricSpace P] (A B : Fin 2 → P) :
    matchDist A B
      = min (dist (A 0) (B 0) + dist (A 1) (B 1)) (dist (A 0) (B 1) + dist (A 1) (B 0)) := by
  apply le_antisymm
  · apply le_min
    · simpa [Fin.sum_univ_two] using matchDist_le A B 1
    · simpa [Fin.sum_univ_two] using matchDist_le A B (Equiv.swap 0 1)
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

/-- With two servers on the line, the matching distance between configurations as the natural
number it is. -/
private theorem matchDist_line (A B : Fin 2 → LineThree) :
    matchDist A B = ((min (lineGap (A 0) (B 0) + lineGap (A 1) (B 1))
      (lineGap (A 0) (B 1) + lineGap (A 1) (B 0)) : ℕ) : ℝ) := by
  rw [matchDist_two]
  simp only [lineThree_dist]
  push_cast
  rfl

/-- On the line `0, 1, 2` with two servers starting at `0` and `1` and the single request `2`,
the configurations `(0, 2)`, `(1, 2)` and `(2, 2)` have a server at the request, matching
distances 1, 2 and 3 from the start, and work values equal to those distances. -/
example : matchDist (![0, 1] : Fin 2 → LineThree) ![0, 2] = 1 ∧
    matchDist (![0, 1] : Fin 2 → LineThree) ![1, 2] = 2 ∧
    matchDist (![0, 1] : Fin 2 → LineThree) ![2, 2] = 3 ∧
    workFn (![0, 1] : Fin 2 → LineThree) [2] ![0, 2] = 1 ∧
    workFn (![0, 1] : Fin 2 → LineThree) [2] ![1, 2] = 2 ∧
    workFn (![0, 1] : Fin 2 → LineThree) [2] ![2, 2] = 3 := by
  have hw : ∀ Y : Fin 2 → LineThree, (∃ i, Y i = 2) →
      workFn (![0, 1] : Fin 2 → LineThree) [2] Y = matchDist ![0, 1] Y := by
    intro Y hY
    rw [show ([2] : List LineThree) = [] ++ [2] from rfl, workFn_append_singleton, workFn_nil]
    exact wfStep_matchDist_of_cover _ 2 Y hY
  have h02 : matchDist (![0, 1] : Fin 2 → LineThree) ![0, 2] = 1 := by
    rw [matchDist_line]
    exact_mod_cast (by decide : min (lineGap 0 0 + lineGap 1 2) (lineGap 0 2 + lineGap 1 0) = 1)
  have h12 : matchDist (![0, 1] : Fin 2 → LineThree) ![1, 2] = 2 := by
    rw [matchDist_line]
    exact_mod_cast (by decide : min (lineGap 0 1 + lineGap 1 2) (lineGap 0 2 + lineGap 1 1) = 2)
  have h22 : matchDist (![0, 1] : Fin 2 → LineThree) ![2, 2] = 3 := by
    rw [matchDist_line]
    exact_mod_cast (by decide : min (lineGap 0 2 + lineGap 1 2) (lineGap 0 2 + lineGap 1 2) = 3)
  refine ⟨h02, h12, h22, ?_, ?_, ?_⟩
  · rw [hw _ ⟨1, rfl⟩, h02]
  · rw [hw _ ⟨1, rfl⟩, h12]
  · rw [hw _ ⟨1, rfl⟩, h22]

/-- On the line `0, 1, 2`, two servers with one at `2` whose matching distance from servers at
`0` and `1` is at most 1 are at `0` and `2`. -/
private theorem line_choice : ∀ a b : Fin 3, (a = 2 ∨ b = 2) →
    min (lineGap 0 a + lineGap 1 b) (lineGap 0 b + lineGap 1 a) ≤ 1 →
      ({a, b} : Multiset (Fin 3)) = {0, 2} := by
  decide

/-- The work function algorithm chooses among the configurations covering a request by its
objective. On the line `0, 1, 2` with distance `|i - j|`, two servers start at `0` and `1` and
the first request is `2`. Its first answer, read as the multiset of server positions so that
the labels of the servers do not matter, is `{0, 2}`: the covering configuration of least
matching distance from the start, ahead of `{1, 2}` and `{2, 2}`. -/
example : ({wfa (![0, 1] : Fin 2 → LineThree) [2] 0, wfa (![0, 1] : Fin 2 → LineThree) [2] 1} :
      Multiset LineThree) = {0, 2} := by
  change ({argMinCover 2 (fun Y : Fin 2 → LineThree =>
      wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y) 0,
    argMinCover 2 (fun Y : Fin 2 → LineThree =>
      wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y) 1} :
      Multiset LineThree) = {0, 2}
  obtain ⟨hmem, hmin⟩ :
      argMinCover 2 (fun Y : Fin 2 → LineThree =>
          wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y)
        ∈ Finset.univ.filter (fun Y : Fin 2 → LineThree => ∃ i, Y i = 2) ∧
      ∀ Z ∈ Finset.univ.filter (fun Y : Fin 2 → LineThree => ∃ i, Y i = 2),
        wfStep 2 (matchDist ![0, 1])
            (argMinCover 2 (fun Y : Fin 2 → LineThree =>
              wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y))
          + matchDist ![0, 1]
            (argMinCover 2 (fun Y : Fin 2 → LineThree =>
              wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y))
          ≤ wfStep 2 (matchDist ![0, 1]) Z + matchDist ![0, 1] Z :=
    Classical.choose_spec (Finset.exists_min_image
      (Finset.univ.filter fun Y : Fin 2 → LineThree => ∃ i, Y i = 2)
      (fun Y => wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y)
      ⟨fun _ => 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩)
  generalize argMinCover 2 (fun Y : Fin 2 → LineThree =>
      wfStep 2 (matchDist ![0, 1]) Y + matchDist ![0, 1] Y) = Y at hmem hmin ⊢
  have hcov : ∃ i, Y i = 2 := (Finset.mem_filter.mp hmem).2
  have hle := hmin ![0, 2] (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩)
  rw [wfStep_matchDist_of_cover ![0, 1] 2 Y hcov,
    wfStep_matchDist_of_cover ![0, 1] 2 ![0, 2] ⟨1, rfl⟩] at hle
  have h02 : matchDist (![0, 1] : Fin 2 → LineThree) ![0, 2] = 1 := by
    rw [matchDist_line]
    exact_mod_cast (by decide : min (lineGap 0 0 + lineGap 1 2) (lineGap 0 2 + lineGap 1 0) = 1)
  have hcost : matchDist ![0, 1] Y ≤ 1 := by linarith
  rw [matchDist_line] at hcost
  have hcostN :
      min (lineGap 0 (Y 0) + lineGap 1 (Y 1)) (lineGap 0 (Y 1) + lineGap 1 (Y 0)) ≤ 1 := by
    exact_mod_cast hcost
  exact line_choice (Y 0) (Y 1) (Fin.exists_fin_two.mp hcov) hcostN

/-- One server on the real line that always moves to the latest request (staying at 0 before
any request). -/
private noncomputable def followReal : Strategy ℝ (Fin 1 → ℝ) := fun q _ => q.getLastD 0

private theorem followReal_feasible :
    StrategyFeasible (kServer (fun _ : Fin 1 => (0 : ℝ))) followReal := by
  have gen : ∀ (past σ : List ℝ), ∀ p ∈ runFrom followReal past σ, p.2 0 = p.1 := by
    intro past σ
    induction σ generalizing past with
    | nil => simp [runFrom]
    | cons r σ ih =>
      intro p hp
      simp only [runFrom, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [followReal]
      · exact ih _ p hp
  intro σ _ p hp
  exact ⟨0, gen [] σ p hp⟩

/-- Distances need not be rational. One server on the real line starts at 0 and serves the
single request `√2`, at the irrational distance `√2`: the matching distance of the move is
`√2`, and, as every feasible one-server strategy is optimal, the offline optimum is `√2`. -/
example : Irrational (dist (0 : ℝ) √2) ∧
    matchDist (fun _ : Fin 1 => (0 : ℝ)) (fun _ => √2) = √2 ∧
    optCost (kServer (fun _ : Fin 1 => (0 : ℝ))) [√2] = ENNReal.ofReal √2 := by
  have hd : dist (0 : ℝ) √2 = √2 := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hm : matchDist (fun _ : Fin 1 => (0 : ℝ)) (fun _ => √2) = √2 := by
    rw [matchDist_fin_one]
    exact hd
  refine ⟨by rw [hd]; exact irrational_sqrt_two, hm, ?_⟩
  rw [optCost_eq_algCost_one _ followReal followReal_feasible]
  have hrun : run followReal [√2] = [(√2, fun _ => √2)] := rfl
  change ENNReal.ofReal (traceCost (fun _ : Fin 1 => (0 : ℝ)) (run followReal [√2])) = _
  rw [hrun]
  simp [traceCost, hm]

/-- On the real line with two servers at `0` and `√2`, serving the requests `√2` and then `0`
by swapping the servers costs 0 in matching distance, although each server moves the
irrational distance `√2`. -/
example : traceCost (![0, √2] : Fin 2 → ℝ) [(√2, ![√2, 0]), (0, ![√2, 0])] = 0 := by
  have hm : matchDist (![0, √2] : Fin 2 → ℝ) ![√2, 0] = 0 := by
    refine le_antisymm ?_ (matchDist_nonneg _ _)
    have h := matchDist_le (![0, √2] : Fin 2 → ℝ) ![√2, 0] (Equiv.swap 0 1)
    have hs : ∑ i, dist ((![0, √2] : Fin 2 → ℝ) i)
        ((![√2, 0] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) = 0 := by
      simp [Fin.sum_univ_two]
    linarith
  simp [traceCost, hm, matchDist_self]

end CslibTest
