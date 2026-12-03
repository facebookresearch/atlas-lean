/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.CoalescingBrownian
import Mathlib.Tactic.FinCases

/-! # Checks for turn coordinates, run boundaries, and sticky paths -/

-- The fixtures and their proofs are local to this test module.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory ProbabilityTheory.CoalescingBrownian
open scoped NNReal ENNReal

namespace CoalescingBrownianTest

-- The seam is at most one grid step away on this circle, not three, nor π/2.
private theorem separation :
    dist (Geometry.line.project (1 / 4)) (Geometry.line.project 1) = 3 / 4 ∧
    dist (Geometry.circle.project (1 / 4)) (Geometry.circle.project 1) = 1 / 4 := by
  constructor
  · norm_num [Geometry.project, Real.dist_eq]
  · change dist ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ((1 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_period, dist_zero_right]
    simpa using (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := 1) (n := 4))

-- A wrap-around pair has a genuine circular starting label, but no such linear branch.
private theorem seamRun :
    run .circle 4 3 2 = {3, 0} ∧ run .line 4 3 2 = ∅ ∧ run .line 4 2 2 = {2, 3} := by
  decide +kernel

-- For n=4, m=2, there is just one interior start (not n-m of them).
private theorem interiorCount : Finset.Ico 1 (4 - 2 : ℕ) = {1} ∧ Finset.Ico 1 (2 - 1 : ℕ) = ∅ := by
  decide

-- A constant path and a path which would cross it at time one if they did not stick.
private def pair : Fin 2 → ℝ≥0 → ℝ := fun i t => if i = 0 then 0 else 1 - t

private theorem pair_paths (i : Fin 2) (t : ℝ≥0) :
    coalesce pair i t = if i = 0 then 0 else if t < 1 then 1 - (t : ℝ) else 0 := by
  classical
  have h0 : attachPath pair 0 = pair := by
    simp [attachPath]
  have times : {s : ℝ≥0 | ∃ j < (1 : Fin 2), pair 1 s = pair j s} = {1} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, he⟩
      have : j = 0 := Fin.ext (by omega)
      have hs : 1 - (s : ℝ) = 0 := by simpa [this, pair] using he
      exact NNReal.eq (sub_eq_zero.mp hs).symm
    · rintro rfl
      exact ⟨0, by decide, by simp [pair]⟩
  have hits : (Finset.univ.filter fun j => j < (1 : Fin 2) ∧ pair 1 1 = pair j 1) = {0} := by
    ext j; fin_cases j <;> simp [pair]
  have list_eq : List.finRange 2 = [0, 1] := by decide
  simp only [coalesce, list_eq, List.foldl_cons, List.foldl_nil, h0]
  simp only [attachPath, times, csInf_singleton, hits, Finset.singleton_nonempty, dite_true,
    Finset.min'_singleton]
  fin_cases i <;> by_cases ht : t < 1 <;> simp [le_of_not_gt, pair, Function.update, *]

-- The singleton lasts exactly until the meeting, and not thereafter. This checks both
-- inequalities in the block definition and the time measure, not just one path value.
private theorem pair_singleton_occupation : occupation (coalesce pair) {0} = 1 := by
  have hblock (s : ℝ≥0) : IsBlock (fun i => coalesce pair i s) {0} ↔ s < 1 := by
    simp only [IsBlock, Finset.mem_singleton, exists_eq_left]
    constructor
    · intro h
      by_contra hs
      have heq := (h 1).mp (by simp [pair_paths, hs])
      exact (by decide : (1 : Fin 2) ≠ 0) heq
    · intro hs j
      fin_cases j
      · simp
      · have hpos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs
        simp [pair_paths, hs, hpos.ne']
  have hevent : {t : ℝ | 0 ≤ t ∧ IsBlock (fun j => coalesce pair j t.toNNReal) {0}} =
      Set.Ico 0 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, hblock]
    by_cases ht : 0 ≤ t
    · simp [ht, ← NNReal.coe_lt_coe, Real.toNNReal_of_nonneg ht]
    · simp [ht]
  rw [occupation, hevent, Real.volume_Ico]
  norm_num

-- Translating a lift by one turn is a meeting on the circle but not on the line.
private theorem periodicContact (x : ℝ) :
    Geometry.circle.project (x + 1) = Geometry.circle.project x ∧
      Geometry.line.project (x + 1) ≠ Geometry.line.project x := by
  exact ⟨AddCircle.coe_add_period 1 x, by simp [Geometry.project]⟩

-- A wrap-around pair remains one whole block even if its least label is not its start.
private theorem wrappedFiber :
    IsBlock (fun i : Fin 4 => if i = 3 then 0 else i) (run .circle 4 3 2) ∧
    ¬ IsBlock (fun i : Fin 4 => if i = 3 then 0 else i) (run .circle 4 0 1) := by
  unfold IsBlock
  decide +kernel

-- The same lifted drivers increase their separation from 1/2 to one at time one.
-- They never meet on the line; projecting before coalescing makes them stick on the circle.
private noncomputable def apart (i : Fin 2) (t : ℝ≥0) : ℝ := if i = 0 then 0 else (t : ℝ) / 2

private theorem gridSeamCollision : gridPaths .line apart 1 2 = 2 ∧
    gridPaths .circle apart 1 2 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  let lift (i : Fin 2) (t : ℝ≥0) := ((i.val : ℝ) + 1) / 2 + apart i t
  have older (s : ℝ≥0) : lift 0 s = 1 / 2 := by norm_num [lift, apart]
  have younger (s : ℝ≥0) : lift 1 s = 1 + (s : ℝ) / 2 := by norm_num [lift, apart]
  have first (E : Type) (x : Fin 2 → ℝ≥0 → E) : coalesce x = attachPath x 1 := by
    have l : List.finRange 2 = [0, 1] := by decide
    have h0 : attachPath x 0 = x := by simp [attachPath]
    simp only [coalesce, l, List.foldl_cons, List.foldl_nil, h0]
  constructor
  · change coalesce lift 1 2 = 2
    have hn (s : ℝ≥0) : ¬ ∃ j < (1 : Fin 2), lift 1 s = lift j s := by
      rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0, older, younger] at h
      linarith [s.coe_nonneg]
    rw [first, attachPath_of_no_contact lift 1 hn, younger]
    norm_num
  · let x := fun i t => Geometry.circle.project (lift i t)
    change coalesce x 1 2 = _
    have contact (s : ℝ≥0) : x 1 s = x 0 s ↔ ∃ k : ℤ, (k : ℝ) = (1 + (s : ℝ)) / 2 := by
      change ((lift 1 s : ℝ) : AddCircle (1 : ℝ)) = (lift 0 s : AddCircle (1 : ℝ)) ↔ _
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff, older, younger]
      simp only [zsmul_eq_mul, mul_one]
      ring_nf
    have hs : IsLeast {s : ℝ≥0 | ∃ j < (1 : Fin 2), x 1 s = x j s} 1 := by
      constructor
      · exact ⟨0, by decide, (contact 1).2 ⟨1, by norm_num⟩⟩
      · rintro s ⟨j, hj, he⟩
        have hj0 : j = 0 := Fin.ext (by omega)
        obtain ⟨k, hk⟩ := (contact s).1 (hj0 ▸ he)
        have hpos : (0 : ℝ) < k := by linarith [s.coe_nonneg]
        have hki : (1 : ℤ) ≤ k := by
          have : (0 : ℤ) < k := by exact_mod_cast hpos
          omega
        have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hki
        exact_mod_cast (show (1 : ℝ) ≤ s by linarith)
    have hj : IsLeast {j | j < (1 : Fin 2) ∧ x 1 1 = x j 1} 0 :=
      ⟨⟨by decide, (contact 1).2 ⟨1, by norm_num⟩⟩, fun _ _ => Fin.zero_le _⟩
    rw [first, attachPath_after x hs hj (by norm_num)]
    change ((lift 0 2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [older]

-- Degenerate zero rate is allowed: even a positive-length run then contributes no marks.
private theorem zeroMarks : (piPoissonKernel (Fin 2) (fun _ => 0)).map
    (fun k => ∑ i, k i) = Measure.dirac 0 := by
  rw [piPoissonKernel_apply, map_sum_pi_poissonMeasure]
  simp [poissonMeasure_zero]

end CoalescingBrownianTest
