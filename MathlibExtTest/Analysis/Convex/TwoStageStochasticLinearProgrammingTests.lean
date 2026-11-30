/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.TwoStageStochasticLinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the deterministic equivalent

The three-scenario test has a nonzero first-stage cost and unequal positive weights, with a third
scenario of weight zero. We compute the three infima and the minimizers directly. A separate
unconstrained first stage has value minus infinity despite finite recourse.
-/

namespace MathlibExtTest.TwoStageStochasticLinearProgramming

open scoped BigOperators Matrix
open MathlibExt.Analysis.Convex.LPDuality

private def A : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => (![1, -1] : Fin 2 → ℝ) i
private def b : Fin 2 → ℝ := ![0, 1]
private def c : Fin 1 → ℝ := ![1]
private def W (s : Fin 3) : Matrix (Fin 1) (Fin 2) ℝ := fun _ =>
  if s = 2 then 0 else ![1, 0]
private def h (s : Fin 3) : Fin 1 → ℝ := fun _ => (![3, 0, 0] : Fin 3 → ℝ) s
private def T (s : Fin 3) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ =>
  (![-3, 2, 0] : Fin 3 → ℝ) s
private def q (s : Fin 3) : Fin 2 → ℝ := ![1, if s = 0 then 1 else 0]
private noncomputable def p : Fin 3 → ℝ := ![1 / 3, 2 / 3, 0]

private def X : Set (Fin 1 → ℝ) := {x | A *ᵥ x ≤ b}
private def Y (s : Fin 3) (x : Fin 1 → ℝ) : Set (Fin 2 → ℝ) :=
  {y | W s *ᵥ y = h s - T s *ᵥ x ∧ 0 ≤ y}
private noncomputable def Q (s : Fin 3) (x : Fin 1 → ℝ) :=
  sInf ((fun y => q s ⬝ᵥ y) '' Y s x)
private noncomputable def F (x : Fin 1 → ℝ) := c ⬝ᵥ x + ∑ s, p s * Q s x
private def J : Set ((Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :=
  {z | z.1 ∈ X ∧ ∀ s, z.2 s ∈ Y s z.1}
private noncomputable def G (z : (Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :=
  c ⬝ᵥ z.1 + ∑ s, p s * (q s ⬝ᵥ z.2 s)
private def R : Set ((Fin 3 → Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :=
  {z | ∀ s, z.1 s ∈ X ∧ z.2 s ∈ Y s (z.1 s)}
private noncomputable def H (z : (Fin 3 → Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :=
  ∑ s, p s * (c ⬝ᵥ z.1 s + q s ⬝ᵥ z.2 s)

private lemma mem_X {x : Fin 1 → ℝ} : x ∈ X ↔ -1 ≤ x 0 ∧ x 0 ≤ 0 := by
  change (∀ i, (A *ᵥ x) i ≤ b i) ↔ _
  constructor
  · intro hx
    have h₀ := hx 0
    have h₁ := hx 1
    simp [A, b, Matrix.mulVec, dotProduct] at h₀ h₁
    exact ⟨by linarith, h₀⟩
  · rintro ⟨hl, hu⟩ i
    fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct] <;> linarith

private lemma mem_Y_zero {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 0 x ↔ y 0 = 3 + 3 * x 0 ∧ 0 ≤ y := by
  simp [Y, W, h, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    funext_iff, sub_neg_eq_add]

private lemma mem_Y_one {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 1 x ↔ y 0 = -(2 * x 0) ∧ 0 ≤ y := by
  simp [Y, W, h, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    funext_iff]

private lemma mem_Y_two {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 2 x ↔ 0 ≤ y := by
  have hzero : W 2 *ᵥ y = h 2 - T 2 *ᵥ x := by
    ext i
    simp [W, h, T, Matrix.mulVec, dotProduct]
  change (W 2 *ᵥ y = h 2 - T 2 *ᵥ x ∧ 0 ≤ y) ↔ _
  simp [hzero]

private def yMin (x : Fin 1 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![3 + 3 * x 0, 0], ![-(2 * x 0), 0], 0]

private lemma yMin_feasible {x : Fin 1 → ℝ} (hx : x ∈ X) (s : Fin 3) : yMin x s ∈ Y s x := by
  obtain ⟨hl, hu⟩ := mem_X.mp hx
  fin_cases s
  · refine mem_Y_zero.mpr ⟨rfl, fun i => ?_⟩
    fin_cases i
    · change 0 ≤ 3 + 3 * x 0
      linarith
    · exact le_rfl
  · refine mem_Y_one.mpr ⟨rfl, fun i => ?_⟩
    fin_cases i
    · change 0 ≤ -(2 * x 0)
      linarith
    · exact le_rfl
  · exact mem_Y_two.mpr le_rfl

private lemma recourse_min {x : Fin 1 → ℝ} (hx : x ∈ X) (s : Fin 3) :
    IsLeast ((fun y => q s ⬝ᵥ y) '' Y s x) (q s ⬝ᵥ yMin x s) := by
  refine ⟨⟨_, yMin_feasible hx s, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  fin_cases s
  · have hy₀ := (mem_Y_zero.mp hy).1
    have hy₁ := (mem_Y_zero.mp hy).2 1
    simpa [q, yMin, dotProduct, Fin.sum_univ_two, hy₀] using hy₁
  · simp [q, yMin, dotProduct, Fin.sum_univ_two, (mem_Y_one.mp hy).1]
  · simpa [q, yMin, dotProduct, Fin.sum_univ_two] using (mem_Y_two.mp hy) 0

private lemma first_cost {x : Fin 1 → ℝ} (hx : x ∈ X) : F x = 1 + (2 / 3 : ℝ) * x 0 := by
  have hQ (s : Fin 3) : Q s x = q s ⬝ᵥ yMin x s := (recourse_min hx s).csInf_eq
  simp [F, c, p, q, yMin, hQ, dotProduct, Fin.sum_univ_succ]
  ring

private lemma joint_cost {z : (Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ J) :
    G z = 1 + (2 / 3 : ℝ) * z.1 0 + z.2 0 1 / 3 := by
  have h₀ := (mem_Y_zero.mp (hz.2 0)).1
  have h₁ := (mem_Y_one.mp (hz.2 1)).1
  simp [G, c, p, q, dotProduct, Fin.sum_univ_succ, h₀, h₁]
  ring

private lemma relaxed_cost {z : (Fin 3 → Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ R) :
    H z = 1 + (4 / 3 : ℝ) * z.1 0 0 - (2 / 3 : ℝ) * z.1 1 0 + z.2 0 1 / 3 := by
  have h₀ := (mem_Y_zero.mp (hz 0).2).1
  have h₁ := (mem_Y_one.mp (hz 1).2).1
  simp [H, c, p, q, dotProduct, Fin.sum_univ_succ, h₀, h₁]
  ring

private def xStar : Fin 1 → ℝ := ![-1]
private lemma xStar_mem : xStar ∈ X := mem_X.mpr (by norm_num [xStar])

-- The third scenario is deliberately feasible but not optimal for its own recourse cost.
private def yStar : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![2, 0], ![3, 0]]
private lemma star_mem : (xStar, yStar) ∈ J := by
  refine ⟨xStar_mem, fun s => ?_⟩
  fin_cases s
  · refine mem_Y_zero.mpr ⟨by norm_num [xStar, yStar], fun i => ?_⟩
    fin_cases i <;> norm_num [yStar]
  · refine mem_Y_one.mpr ⟨by norm_num [xStar, yStar], fun i => ?_⟩
    fin_cases i <;> norm_num [yStar]
  · refine mem_Y_two.mpr (fun i => ?_)
    fin_cases i <;> norm_num [yStar]

private lemma first_star : F xStar = 1 / 3 := by rw [first_cost xStar_mem]; norm_num [xStar]
private lemma joint_star : G (xStar, yStar) = 1 / 3 := by
  rw [joint_cost star_mem]
  norm_num [xStar, yStar]

-- Exact first-stage minimizers, including the optimal decision with a negative coordinate.
private lemma min_first {x : Fin 1 → ℝ} (hx : x ∈ X) : IsMinOn F X x ↔ x 0 = -1 := by
  rw [isMinOn_iff]
  constructor
  · intro hm
    have hmin := hm _ xStar_mem
    rw [first_cost hx, first_star] at hmin
    linarith [(mem_X.mp hx).1]
  · intro heq x' hx'
    rw [first_cost hx, first_cost hx', heq]
    linarith [(mem_X.mp hx').1]

-- The positive-weight free coordinate must be zero, but there is no such requirement in scenario 2.
private lemma min_joint {z : (Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ J) :
    IsMinOn G J z ↔ z.1 0 = -1 ∧ z.2 0 1 = 0 := by
  rw [isMinOn_iff]
  have ht : 0 ≤ z.2 0 1 := (mem_Y_zero.mp (hz.2 0)).2 1
  have hx := (mem_X.mp hz.1).1
  constructor
  · intro hm
    have hmin := hm _ star_mem
    rw [joint_cost hz, joint_star] at hmin
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx', ht'⟩ z' hz'
    have ht'' : 0 ≤ z'.2 0 1 := (mem_Y_zero.mp (hz'.2 0)).2 1
    have hx'' := (mem_X.mp hz'.1).1
    rw [joint_cost hz, joint_cost hz', hx', ht']
    linarith

example : IsMinOn F X xStar ∧ IsMinOn G J (xStar, yStar) ∧ Q 2 xStar < q 2 ⬝ᵥ yStar 2 := by
  refine ⟨(min_first xStar_mem).mpr rfl, (min_joint star_mem).mpr ⟨rfl, rfl⟩, ?_⟩
  change sInf ((fun y => q 2 ⬝ᵥ y) '' Y 2 xStar) < _
  rw [(recourse_min xStar_mem 2).csInf_eq]
  norm_num [q, yMin, yStar, dotProduct, Fin.sum_univ_two]

example : (⨅ x : X, (F x : EReal)) = ((1 / 3 : ℝ) : EReal) ∧
    (⨅ z : J, (G z : EReal)) = ((1 / 3 : ℝ) : EReal) := by
  constructor
  · refine le_antisymm ?_ (le_iInf fun x => EReal.coe_le_coe_iff.mpr ?_)
    · simpa only [first_star] using iInf_le (fun x : X => (F x : EReal)) ⟨xStar, xStar_mem⟩
    · rw [← first_star]
      exact isMinOn_iff.mp ((min_first xStar_mem).mpr rfl) x x.property
  · refine le_antisymm ?_ (le_iInf fun z => EReal.coe_le_coe_iff.mpr ?_)
    · simpa only [joint_star] using iInf_le (fun z : J => (G z : EReal)) ⟨_, star_mem⟩
    · rw [← joint_star]
      exact isMinOn_iff.mp ((min_joint star_mem).mpr ⟨rfl, rfl⟩) z z.property

example : (⨅ z : R, (H z : EReal)) = ((-1 / 3 : ℝ) : EReal) := by
  let r : R := ⟨(![xStar, 0, xStar], 0), fun s => by
    fin_cases s
    · exact ⟨xStar_mem, mem_Y_zero.mpr ⟨by norm_num [xStar], le_rfl⟩⟩
    · exact ⟨mem_X.mpr (by simp), mem_Y_one.mpr ⟨by simp, le_rfl⟩⟩
    · exact ⟨xStar_mem, mem_Y_two.mpr le_rfl⟩⟩
  have hr : H r = -1 / 3 := by rw [relaxed_cost r.property]; norm_num [r, xStar]
  refine le_antisymm ?_ (le_iInf fun z => EReal.coe_le_coe_iff.mpr ?_)
  · simpa only [hr] using iInf_le (fun z : R => (H z : EReal)) r
  · have h₀ := (mem_X.mp (z.property 0).1).1
    have h₁ := (mem_X.mp (z.property 1).1).2
    have h₂ : 0 ≤ z.val.2 0 1 := (mem_Y_zero.mp (z.property 0).2).2 1
    rw [relaxed_cost z.property]
    linarith

-- Client: lift the first-stage minimizer and certify the separate joint witness via the public API.
example : (∃ y, (xStar, y) ∈ J ∧ IsMinOn G J (xStar, y)) ∧ IsMinOn G J (xStar, yStar) := by
  have hp (s : Fin 3) : 0 ≤ p s := by fin_cases s <;> norm_num [p]
  have hp_sum : ∑ s, p s = 1 := by norm_num [p, Fin.sum_univ_three]
  have hrec (x : Fin 1 → ℝ) (hx : x ∈ X) (s : Fin 3) :
      (Y s x).Nonempty ∧ BddBelow ((fun y => q s ⬝ᵥ y) '' Y s x) :=
    ⟨⟨_, yMin_feasible hx s⟩, (recourse_min hx s).bddBelow⟩
  have result := two_stage_deterministic_equivalent.1 (m := fun _ => 1) (d := fun _ => 2)
    A b c W h T q p hp hp_sum ⟨xStar, xStar_mem⟩ hrec
  have hmin := (min_first xStar_mem).mpr rfl
  refine ⟨result.2.2.1 xStar xStar_mem hmin, (result.2.1 _ star_mem).mpr ⟨hmin, ?_⟩⟩
  intro s hpos
  change 0 < p s at hpos
  change q s ⬝ᵥ yStar s = Q s xStar
  have hQ : Q s xStar = q s ⬝ᵥ yMin xStar s := (recourse_min xStar_mem s).csInf_eq
  rw [hQ]
  fin_cases s
  · norm_num [q, yStar, yMin, xStar, dotProduct, Fin.sum_univ_two]
  · norm_num [q, yStar, yMin, xStar, dotProduct, Fin.sum_univ_two]
  · norm_num [p] at hpos

-- A free first-stage scalar, one scenario, and an empty recourse vector with cost zero.
example :
    let A : Matrix (Fin 0) (Fin 1) ℝ := 0
    let W : Matrix (Fin 0) (Fin 0) ℝ := 0
    let X : Set (Fin 1 → ℝ) := {x | A *ᵥ x ≤ 0}
    let Y : Set (Fin 0 → ℝ) := {y | W *ᵥ y = 0 ∧ 0 ≤ y}
    let Q := sInf ((fun y => (0 : Fin 0 → ℝ) ⬝ᵥ y) '' Y)
    let c : Fin 1 → ℝ := ![1]
    (⨅ x : X, (c ⬝ᵥ x + Q : ℝ) : EReal) = ⊥ ∧
      (⨅ z : X × Y, (c ⬝ᵥ z.1 + (0 : Fin 0 → ℝ) ⬝ᵥ z.2 : ℝ) : EReal) = ⊥ := by
  intro A W X Y Q c
  have hx (a : ℝ) : ![a] ∈ X := fun i => Fin.elim0 i
  have hy : 0 ∈ Y := ⟨funext fun i => Fin.elim0 i, le_rfl⟩
  have hQ : Q = 0 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨0, hy, by simp⟩, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    simp
  constructor
  · by_contra hne
    obtain ⟨a, _, ha⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hne)
    have hb := iInf_le (fun x : X => ((c ⬝ᵥ x + Q : ℝ) : EReal)) ⟨![a], hx a⟩
    exact ha.not_ge (by simpa [c, hQ, dotProduct] using hb)
  · by_contra hne
    obtain ⟨a, _, ha⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hne)
    have hb := iInf_le (fun z : X × Y => ((c ⬝ᵥ z.1 + (0 : Fin 0 → ℝ) ⬝ᵥ z.2 : ℝ) : EReal))
      (⟨![a], hx a⟩, ⟨0, hy⟩)
    exact ha.not_ge (by simpa [c, dotProduct] using hb)

end MathlibExtTest.TwoStageStochasticLinearProgramming
