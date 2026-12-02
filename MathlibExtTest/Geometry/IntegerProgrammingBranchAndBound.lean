/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.IntegerProgrammingBranchAndBound

/-!
# Tests for integer branch and bound and Chvátal–Gomory cuts

The interval oracle independently solves the one-dimensional real relaxations. The regressions
check the actual search trace using only the public execution laws, not its correctness theorem
or reductions of imported definitions.
-/

open MathlibExt.Geometry.IntegerProgramming

private def box (lo hi : ℤ) : Box 1 := ⟨fun _ ↦ lo, fun _ ↦ hi⟩

private abbrev root := box (-2) 1
private abbrev left := box (-2) (-1)
private abbrev right := box 0 1

private noncomputable def halfPoint : Fin 1 → ℝ := fun _ ↦ -1 / 2

private theorem onlyCoord (j : Fin 1) : j = 0 := Subsingleton.elim _ _

private theorem floor_half : ⌊(-1 / 2 : ℝ)⌋ = -1 := by norm_num

private theorem halfFractional : (⌊halfPoint 0⌋ : ℝ) ≠ halfPoint 0 := by
  dsimp [halfPoint]
  rw [floor_half]
  norm_num

private theorem lowerSplit : root.splitLE 0 (-1) = left := by
  rw [Box.splitLE_eq]
  have h : Function.update root.upper 0 (-1) = left.upper := by
    funext j
    rw [onlyCoord j, Function.update_self]
    rfl
  rw [h]
  rfl

private theorem upperSplit : root.splitGE 0 (-1) = right := by
  rw [Box.splitGE_eq]
  have h : Function.update root.lower 0 (-1 + 1) = right.lower := by
    funext j
    rw [onlyCoord j, Function.update_self]
    rfl
  rw [h]
  rfl

/-- The signed split at `-1/2` cuts between `-1` and `0` and both children are strict. -/
example : Disjoint left.points right.points ∧ left.points ∪ right.points = root.points ∧
    left.points ⊂ root.points ∧ right.points ⊂ root.points := by
  have hb : root.Contains halfPoint := Box.contains_iff.mpr fun j ↦ by
    norm_num [box, halfPoint]
  simpa only [halfPoint, floor_half, lowerSplit, upperSplit] using
    (Box.split_fractional hb halfFractional).2

/-- Check the adjacent lattice points against the independently specified child boxes. -/
example : (fun _ ↦ (-1 : ℤ)) ∈ left.points ∧ (fun _ ↦ (-1 : ℤ)) ∉ right.points ∧
    (fun _ ↦ (0 : ℤ)) ∉ left.points ∧ (fun _ ↦ (0 : ℤ)) ∈ right.points := by
  simp only [Box.mem_points_iff, Box.contains_iff, toReal_apply]
  norm_num [box]

private def firstCoord (v : Fin 1 → ℝ) (h : ∃ j, (⌊v j⌋ : ℝ) ≠ v j) :
    {j : Fin 1 // (⌊v j⌋ : ℝ) ≠ v j} :=
  ⟨0, by obtain ⟨j, hj⟩ := h; rwa [onlyCoord j] at hj⟩

private def headPolicy : Policy 1 where
  selectNode B rest := ⟨(B, rest), .refl _⟩
  selectCoord := firstCoord

private def secondPolicy : Policy 1 where
  selectNode B
    | [] => ⟨(B, []), .refl _⟩
    | C :: rest => ⟨(C, B :: rest), .swap B C rest⟩
  selectCoord := firstCoord

private def intervalRegion (lo hi : ℝ) : Set (Fin 1 → ℝ) := {x | lo ≤ x 0 ∧ x 0 ≤ hi}

private noncomputable def intervalOracle (lo hi : ℝ) (B : Box 1) :
    Relaxation (intervalRegion lo hi) (fun _ ↦ 1) B := by
  classical
  exact if h : max (B.lower 0 : ℝ) lo ≤ min (B.upper 0 : ℝ) hi then
    .optimal (fun _ ↦ min (B.upper 0 : ℝ) hi) ⟨(le_max_right _ _).trans h, min_le_right _ _⟩
      (Box.contains_iff.mpr fun j ↦ by
        rw [onlyCoord j]
        exact ⟨(le_max_left _ _).trans h, min_le_left _ _⟩)
      (fun x hx hb ↦ by
        have htop : x 0 ≤ min (B.upper 0 : ℝ) hi := le_min (Box.contains_iff.mp hb 0).2 hx.2
        simpa only [dotProduct, Fin.sum_univ_one, one_mul] using htop)
  else .infeasible (fun x hx hb ↦
    let hbox := Box.contains_iff.mp hb 0
    h ((max_le hbox.1 hx.1).trans (le_min hbox.2 hx.2)))

private theorem intervalOpt (lo hi : ℝ) (B : Box 1) (t : ℝ)
    (ht : min (B.upper 0 : ℝ) hi = t) (h : max (B.lower 0 : ℝ) lo ≤ t) :
    ∃ hs hb hm, intervalOracle lo hi B = .optimal (fun _ ↦ t) hs hb hm := by
  subst t
  unfold intervalOracle
  rw [dite_eq_left h]
  exact ⟨_, _, _, rfl⟩

private theorem advanceEmpty (policy : Policy 1) (lo hi : ℝ) (B : Box 1)
    (h : ¬ max (B.lower 0 : ℝ) lo ≤ min (B.upper 0 : ℝ) hi)
    (rest : List (Box 1)) (best : Option (Fin 1 → ℤ)) :
    advance policy (intervalOracle lo hi B) rest best = ⟨rest, best⟩ := by
  unfold intervalOracle
  rw [dite_eq_right h, advance_infeasible]

private theorem advanceRoot (policy : Policy 1) (lo : ℝ) (hlo : lo ≤ -1 / 2) :
    advance policy (intervalOracle lo (-1 / 2) root) [] none = ⟨[left, right], none⟩ := by
  obtain ⟨hs, hb, hm, he⟩ := intervalOpt lo (-1 / 2) root (-1 / 2)
    (by norm_num [box, min_eq_right]) (max_le (by norm_num [box]) hlo)
  have hf : ∃ j : Fin 1, (⌊(-1 / 2 : ℝ)⌋ : ℝ) ≠ -1 / 2 := ⟨0, halfFractional⟩
  rw [he, advance_split (v := fun _ ↦ (-1 / 2 : ℝ)) policy [] (by simp) hf]
  rw [onlyCoord ((policy.selectCoord (fun _ ↦ -1 / 2) hf).1)]
  simp only [floor_half, lowerSplit, upperSplit]

private theorem advanceLeft (policy : Policy 1) (rest : List (Box 1)) :
    advance policy (intervalOracle (-10) (-1 / 2) left) rest none =
      ⟨rest, some (fun _ ↦ -1)⟩ := by
  obtain ⟨hs, hb, hm, he⟩ := intervalOpt (-10) (-1 / 2) left (-1)
    (by norm_num [box, min_eq_left]) (by norm_num [box, max_eq_left])
  rw [he, advance_integral policy rest (by simp) (by intro j; norm_num)]
  congr
  funext j
  norm_num

private theorem advanceRight (policy : Policy 1) (lo : ℝ) (rest : List (Box 1))
    (best : Option (Fin 1 → ℤ)) :
    advance policy (intervalOracle lo (-1 / 2) right) rest best = ⟨rest, best⟩ := by
  apply advanceEmpty
  intro h
  have hle := (le_max_left (right.lower 0 : ℝ) lo).trans (h.trans (min_le_right _ _))
  norm_num [box] at hle

/-- Head-first examines the root, the integral left child, then the infeasible right child. -/
example : branchAndBound root headPolicy (intervalOracle (-10) (-1 / 2)) =
    ⟨[root, left, right], some (fun _ ↦ -1)⟩ := by
  let oracle := intervalOracle (-10) (-1 / 2)
  have h₀ : step headPolicy oracle ⟨[root], none⟩ = some (root, ⟨[left, right], none⟩) := by
    rw [step_cons]
    change some (root, advance headPolicy (oracle root) [] none) = _
    rw [advanceRoot headPolicy (-10) (by norm_num)]
  have h₁ : step headPolicy oracle ⟨[left, right], none⟩ =
      some (left, ⟨[right], some (fun _ ↦ -1)⟩) := by
    rw [step_cons]
    simp only [headPolicy, oracle, advanceLeft]
  have h₂ : step headPolicy oracle ⟨[right], some (fun _ ↦ -1)⟩ =
      some (right, ⟨[], some (fun _ ↦ -1)⟩) := by
    rw [step_cons]
    simp only [headPolicy, oracle, advanceRight]
  rw [branchAndBound_start, runFrom_step _ _ h₀, runFrom_step _ _ h₁,
    runFrom_step _ _ h₂, runFrom_done]

/-- A different legal policy processes the right child first, with the same integer answer. -/
example : branchAndBound root secondPolicy (intervalOracle (-10) (-1 / 2)) =
    ⟨[root, right, left], some (fun _ ↦ -1)⟩ := by
  let oracle := intervalOracle (-10) (-1 / 2)
  have h₀ : step secondPolicy oracle ⟨[root], none⟩ = some (root, ⟨[left, right], none⟩) := by
    rw [step_cons]
    change some (root, advance secondPolicy (oracle root) [] none) = _
    rw [advanceRoot secondPolicy (-10) (by norm_num)]
  have h₁ : step secondPolicy oracle ⟨[left, right], none⟩ = some (right, ⟨[left], none⟩) := by
    rw [step_cons]
    simp only [secondPolicy, oracle, advanceRight]
  have h₂ : step secondPolicy oracle ⟨[left], none⟩ =
      some (left, ⟨[], some (fun _ ↦ -1)⟩) := by
    rw [step_cons]
    simp only [secondPolicy, oracle, advanceLeft]
  rw [branchAndBound_start, runFrom_step _ _ h₀, runFrom_step _ _ h₁,
    runFrom_step _ _ h₂, runFrom_done]

/-- In the real singleton `{-1/2}`, the root is feasible and neither child is. -/
example : branchAndBound root headPolicy (intervalOracle (-1 / 2) (-1 / 2)) =
    ⟨[root, left, right], none⟩ := by
  let oracle := intervalOracle (-1 / 2) (-1 / 2)
  have h₀ : step headPolicy oracle ⟨[root], none⟩ = some (root, ⟨[left, right], none⟩) := by
    rw [step_cons]
    change some (root, advance headPolicy (oracle root) [] none) = _
    rw [advanceRoot headPolicy (-1 / 2) le_rfl]
  have hL : advance headPolicy (oracle left) [right] none = ⟨[right], none⟩ := by
    apply advanceEmpty
    norm_num [box, max_eq_right, min_eq_left]
  have h₁ : step headPolicy oracle ⟨[left, right], none⟩ = some (left, ⟨[right], none⟩) := by
    rw [step_cons]
    change some (left, advance headPolicy (oracle left) [right] none) = _
    rw [hL]
  have h₂ : step headPolicy oracle ⟨[right], none⟩ = some (right, ⟨[], none⟩) := by
    rw [step_cons]
    simp only [headPolicy, oracle, advanceRight]
  rw [branchAndBound_start, runFrom_step _ _ h₀, runFrom_step _ _ h₁,
    runFrom_step _ _ h₂, runFrom_done]

private noncomputable def flatOracle (B : Box 1) :
    Relaxation (intervalRegion (-10) (-1 / 2)) (fun _ ↦ 0) B :=
  match intervalOracle (-10) (-1 / 2) B with
  | .infeasible he => .infeasible he
  | .optimal v hs hb _ => .optimal v hs hb (by simp [dotProduct])

/-- A bound tie prunes even when the integral optimizer `-1` differs from the incumbent `-2`. -/
example : step headPolicy flatOracle ⟨[left], some (fun _ ↦ -2)⟩ =
    some (left, ⟨[], some (fun _ ↦ -2)⟩) := by
  obtain ⟨hs, hb, hm, he⟩ := intervalOpt (-10) (-1 / 2) left (-1)
    (by norm_num [box, min_eq_left]) (by norm_num [box, max_eq_left])
  rw [step_cons]
  change some (left, advance headPolicy (flatOracle left) [] (some fun _ ↦ -2)) = _
  simp only [flatOracle, he]
  rw [advance_prune]
  exact ⟨fun _ ↦ -2, rfl, by simp [dotProduct]⟩

private noncomputable def rows : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 3]
private noncomputable def bounds : Fin 2 → ℝ := ![-1 / 2, -3 / 2]

/-- The aggregate integral row has a negative fractional RHS. Both positive weights are used. -/
example (x : Fin 1 → ℤ) (h₀ : (x 0 : ℝ) ≤ -1 / 2)
    (h₁ : 3 * (x 0 : ℝ) ≤ -3 / 2) : x 0 ≤ -1 := by
  have h := chvatalGomory_valid rows bounds (fun _ ↦ 1 / 4) (fun _ ↦ 1) x
    (by intro i; norm_num) (by
      intro i
      fin_cases i
      · simpa [rows, bounds, dotProduct, Fin.sum_univ_one] using h₀
      · simpa [rows, bounds, dotProduct, Fin.sum_univ_one] using h₁)
    (by intro j; norm_num [rows, Fin.sum_univ_two])
  norm_num [dotProduct, bounds, Fin.sum_univ_one, Fin.sum_univ_two] at h
  exact h

/-- The real point at `-1/2` satisfies both original rows but violates the rounded cut. -/
example : (∀ i, dotProduct (rows i) halfPoint ≤ bounds i) ∧
    ((⌊dotProduct (fun _ ↦ (1 / 4 : ℝ)) bounds⌋ : ℤ) : ℝ) <
      dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) halfPoint := by
  constructor
  · intro i
    fin_cases i <;> norm_num [rows, bounds, halfPoint, dotProduct, Fin.sum_univ_one]
  · norm_num [bounds, halfPoint, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
