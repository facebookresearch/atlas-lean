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

-- Formula for one insertion, including both sides of the attained first-contact time.
private theorem insert_at_first {n : ℕ} {E : Type*} (x : Fin n → ℝ≥0 → E) {i j : Fin n}
    {s : ℝ≥0} (hs : IsLeast {t | ∃ k < i, x i t = x k t} s)
    (hj : IsLeast {k | k < i ∧ x i s = x k s} j) (k : Fin n) (t : ℝ≥0) :
    attachPath x i k t = if k = i ∧ s ≤ t then x j t else x k t := by
  classical
  by_cases hk : k = i
  · subst k
    by_cases ht : s ≤ t
    · simpa [ht] using attachPath_after x hs hj ht
    · simp [attachPath, hs.csInf_eq, ht]
  · simp [attachPath, hk]

private noncomputable def displacement (i : Fin 3) (t : ℝ≥0) : ℝ :=
  if i = 0 then 0 else if i = 1 then (t : ℝ) / 6 else -(t : ℝ) / 6

private noncomputable def tripleRaw (i : Fin 3) (t : ℝ≥0) : AddCircle (1 : ℝ) :=
  Geometry.circle.project (((i.val : ℝ) + 1) / 3 + displacement i t)

private theorem triple_raw (t : ℝ≥0) :
    tripleRaw 0 t = ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) ∧
    tripleRaw 1 t = ((2 / 3 + (t : ℝ) / 6 : ℝ) : AddCircle (1 : ℝ)) ∧
    tripleRaw 2 t = ((1 - (t : ℝ) / 6 : ℝ) : AddCircle (1 : ℝ)) := by
  norm_num [tripleRaw, Geometry.project, displacement, sub_eq_add_neg, neg_div]

private theorem not_one_turn_apart {a b : ℝ} (hp : 0 < a - b) (hlt : a - b < 1) :
    (a : AddCircle (1 : ℝ)) ≠ (b : AddCircle (1 : ℝ)) := by
  intro h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at hp hlt
  have hk₁ : (0 : ℤ) < k := by exact_mod_cast hp
  have hk₂ : k < (1 : ℤ) := by exact_mod_cast hlt
  omega

-- Label 1 first meets 0 at time 4 (a full turn apart in the lift).
private theorem firstOne : IsLeast {t | ∃ j < (1 : Fin 3), tripleRaw 1 t = tripleRaw j t} 4 := by
  constructor
  · refine ⟨0, by decide, ?_⟩
    rw [(triple_raw 4).2.1, (triple_raw 4).1]
    convert AddCircle.coe_add_period (1 : ℝ) (1 / 3) using 2
    norm_num
  · rintro t ⟨j, hj, hit⟩
    have : j = 0 := Fin.ext (by omega)
    rw [this, (triple_raw t).2.1, (triple_raw t).1] at hit
    by_contra! ht
    have ht' : (t : ℝ) < 4 := ht
    exact not_one_turn_apart (by linarith [t.coe_nonneg]) (by linarith) hit

private noncomputable def stageOne := attachPath tripleRaw 1

private theorem stageOne_path (k : Fin 3) (t : ℝ≥0) :
    stageOne k t = if k = 1 ∧ 4 ≤ t then tripleRaw 0 t else tripleRaw k t := by
  have hz : IsLeast {j | j < (1 : Fin 3) ∧ tripleRaw 1 4 = tripleRaw j 4} 0 := by
    obtain ⟨j, hj, h⟩ := firstOne.1
    have : j = 0 := Fin.ext (by omega)
    exact ⟨⟨by decide, this ▸ h⟩, fun _ _ => Fin.zero_le _⟩
  exact insert_at_first tripleRaw firstOne hz k t

-- A separation in the open interval (0,1) excludes every competing modular hit:
-- label 2 cannot meet 0 by time 1, nor label 1 before time 1.
private theorem two_misses_zero {t : ℝ≥0} (ht : t ≤ 1) : stageOne 2 t ≠ stageOne 0 t := by
  simp only [stageOne_path, show (2 : Fin 3) ≠ 1 by decide, zero_ne_one, false_and, ite_false,
    (triple_raw t).2.2, (triple_raw t).1]
  have ht' : (t : ℝ) ≤ 1 := ht
  exact not_one_turn_apart (by linarith) (by linarith [t.coe_nonneg])

private theorem firstTwo : IsLeast {t | ∃ j < (2 : Fin 3), stageOne 2 t = stageOne j t} 1 := by
  constructor
  · refine ⟨1, by decide, ?_⟩
    norm_num [stageOne_path, (triple_raw 1).2.1, (triple_raw 1).2.2]
  · rintro t ⟨j, hj, hit⟩
    by_contra! ht
    have ht' : (t : ℝ) < 1 := ht
    have h4 : ¬(4 : ℝ≥0) ≤ t := not_le_of_gt (ht.trans (by norm_num))
    rcases eq_or_ne j 0 with rfl | hj0
    · exact two_misses_zero ht.le hit
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst j
      simp only [stageOne_path, h4, and_false, ite_false, (triple_raw t).2.2,
        (triple_raw t).2.1] at hit
      exact not_one_turn_apart (by linarith) (by linarith [t.coe_nonneg]) hit

private theorem firstTwoLabel : IsLeast {j | j < (2 : Fin 3) ∧ stageOne 2 1 = stageOne j 1} 1 := by
  obtain ⟨j, hj, he⟩ := firstTwo.1
  have hn : j ≠ 0 := fun h => two_misses_zero le_rfl (h ▸ he)
  have ho : j = 1 := Fin.ext (by omega)
  refine ⟨⟨by decide, ho ▸ he⟩, ?_⟩
  rintro k ⟨_, hk⟩
  have : k ≠ 0 := fun h => two_misses_zero le_rfl (h ▸ hk)
  omega

-- The youngest label inherits the middle label's *coalesced* future, not its free driver.
private theorem inherited_grid_path (k : Fin 3) (t : ℝ≥0) :
    gridPaths .circle displacement k t =
      if k = 2 ∧ 1 ≤ t then (if 4 ≤ t then tripleRaw 0 t else tripleRaw 1 t)
      else if k = 1 ∧ 4 ≤ t then tripleRaw 0 t else tripleRaw k t := by
  have order : List.finRange 3 = [0, 1, 2] := by decide
  have h0 : attachPath tripleRaw 0 = tripleRaw := by simp [attachPath]
  change coalesce tripleRaw k t = _
  simp only [coalesce, order, List.foldl_cons, List.foldl_nil, h0]
  change attachPath stageOne 2 k t = _
  rw [insert_at_first stageOne firstTwo firstTwoLabel, stageOne_path, stageOne_path]
  simp

private theorem inherited_grid_values :
    gridPaths .circle displacement 2 1 = ((5 / 6 : ℝ) : AddCircle (1 : ℝ)) ∧
    (∀ i, gridPaths .circle displacement i 4 = ((1 / 3 : ℝ) : AddCircle (1 : ℝ))) ∧
    (∀ i, gridPaths .circle displacement i 5 = ((1 / 3 : ℝ) : AddCircle (1 : ℝ))) ∧
    tripleRaw 1 5 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
    tripleRaw 1 5 ≠ gridPaths .circle displacement 2 5 := by
  have hraw : tripleRaw 1 5 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [(triple_raw 5).2.1]
    convert AddCircle.coe_add_period (1 : ℝ) (1 / 2) using 2
    norm_num
  have hpos (t : ℝ≥0) (ht : 4 ≤ t) (k : Fin 3) :
      gridPaths .circle displacement k t = ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) := by
    have h₁ : 1 ≤ t := le_trans (by norm_num : (1 : ℝ≥0) ≤ 4) ht
    fin_cases k <;> simp [inherited_grid_path, ht, h₁, (triple_raw t).1]
  refine ⟨?_, hpos 4 le_rfl, hpos 5 (by norm_num), hraw, ?_⟩
  · norm_num [inherited_grid_path, (triple_raw 1).2.1]
  · rw [hraw, hpos 5 (by norm_num)]
    exact not_one_turn_apart (by norm_num) (by norm_num)

-- Degenerate zero rate is allowed: even a positive-length run then contributes no marks.
private theorem zeroMarks : (piPoissonKernel (Fin 2) (fun _ => 0)).map
    (fun k => ∑ i, k i) = Measure.dirac 0 := by
  rw [piPoissonKernel_apply, map_sum_pi_poissonMeasure]
  simp [poissonMeasure_zero]

-- A two-coordinate product row selects the corresponding sample, not a common coordinate.
private theorem product_coordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) (x y : Ω) :
    (Drivers.ofProduct hB hm 2).noise 0 t ![x, y] = B t x ∧
      (Drivers.ofProduct hB hm 2).noise 1 t ![x, y] = B t y := ⟨rfl, rfl⟩

-- Translation is pathwise; the grid-start interpretation needs zero initial displacement.
private theorem nonzero_displacement_start :
    gridPaths .line (n := 2) (fun _ _ => 1) 0 0 = 3 / 2 := by
  classical
  let x (i : Fin 2) (_ : ℝ≥0) : ℝ := ((i.val : ℝ) + 1) / 2 + 1
  have ord : List.finRange 2 = [0, 1] := by decide
  have h0 : attachPath x 0 = x := by simp [attachPath]
  change coalesce x 0 0 = _
  simp only [coalesce, ord, List.foldl_cons, List.foldl_nil, h0]
  norm_num [attachPath, Function.update, x]

-- The size-one class uses both singleton occupations. Size zero and the whole sample
-- are excluded even if the whole-sample block persists forever.
private theorem two_label_spectrum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Drivers 2 P) (g : Geometry) (ω : Ω) :
    D.totalLength g 1 ω = occupation (D.paths g ω) {0} + occupation (D.paths g ω) {1} ∧
    (∀ i, D.branchLength g i 0 ω = 0 ∧ D.branchLength g i 2 ω = 0) ∧
    D.totalLength g 2 ω = 0 := by
  have h₀ : run g 2 0 1 = {0} := by cases g <;> decide +kernel
  have h₁ : run g 2 1 1 = {1} := by cases g <;> decide +kernel
  simp [Drivers.totalLength, Drivers.branchLength, Finset.sum_range_succ, h₀, h₁]

-- The very event used by the edge-negligibility statement: with n=2 and length one,
-- thresholds 1, 2, 3 lie below, exactly at, and above the scaled length.
private theorem edge_tail_boundary :
    (∀ (n : ℕ) (_ : 0 < n) (ε : ℝ) (_ : 0 < ε),
      () ∈ scaledLengthTail n ε (fun _ : Unit => ⊤)) ∧
    () ∈ scaledLengthTail 2 1 (fun _ : Unit => 1) ∧
    () ∈ scaledLengthTail 2 2 (fun _ : Unit => 1) ∧
    () ∉ scaledLengthTail 2 3 (fun _ : Unit => 1) ∧
    () ∉ scaledLengthTail 2 1 (fun _ : Unit => 0) := by
  refine ⟨?_, ?_⟩
  · intro n hn ε _
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    simp [scaledLengthTail, hn']
  · norm_num [scaledLengthTail]

end CoalescingBrownianTest
