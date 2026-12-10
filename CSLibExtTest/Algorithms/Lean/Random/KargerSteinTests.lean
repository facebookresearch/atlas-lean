/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.KargerStein

/-! # FastCut regression fixtures -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Karger

open scoped ENNReal

private def weightedEdges : List (ℕ × ℕ) := [(0, 1), (0, 1), (1, 2)]

private def six : State ℕ := ⟨List.range 6, weightedEdges⟩

private theorem six_valid : six.Valid := by
  constructor
  · decide
  · simp [six, weightedEdges]

-- Six vertices use the base case, with no paired draw.
example : fastCut six six_valid =
    (contractTo 2 six).map (fun (s, f) => terminalCut s ∘ f) := by
  rw [fastCut.eq_def]
  rfl

-- Seven shrinks to six, not seven: check both sides of the ceiling.
private theorem target_seven : fastCutTarget 7 = 6 := by
  apply (Nat.ceil_eq_iff (by decide : 6 ≠ 0)).2
  have hroot : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h₁ : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  constructor
  · have h := (lt_div_iff₀ hroot).2 (show (4 : ℝ) * Real.sqrt 2 < 7 by linarith)
    linarith
  · have h := (div_le_iff₀ hroot).2 (show (7 : ℝ) ≤ 5 * Real.sqrt 2 by linarith)
    linarith

private def seven : State ℕ := ⟨List.range 7, weightedEdges⟩

private theorem seven_valid : seven.Valid := by
  constructor
  · decide
  · simp [seven, weightedEdges]

private noncomputable def sevenBranch : PMF (ℕ → Bool) :=
  (contractTo 6 seven).bindOnSupport fun o ho =>
    have h := contractTo_spec seven_valid (by decide) ho
    (fastCut o.1 h.1).map fun X => X ∘ o.2

-- At seven vertices there is a pair of recursive branches, each contracting toward six.
example : fastCut seven seven_valid =
    (sevenBranch.bind fun X => sevenBranch.bind fun Y => PMF.pure (X, Y)).map
      (fun (X, Y) => lighterCut seven X Y) := by
  have he : seven.edges ≠ [] := by decide
  have hn : ¬ seven.verts.length < 7 := by decide
  rw [fastCut.eq_def, dite_eq_right he, dite_eq_right hn]
  dsimp only
  have ht : fastCutTarget seven.verts.length = 6 := target_seven
  have hbranch (t : ℕ) (heq : t = 6) (h : 2 ≤ t ∧ t < seven.verts.length) :
      ((contractTo t seven).bindOnSupport fun o ho =>
        have hs := contractTo_spec seven_valid h.2.le ho
        (fastCut o.1 hs.1).map fun X => X ∘ o.2) = sevenBranch := by
    subst t
    rfl
  rw [hbranch _ ht (fastCutTarget_bounds (Nat.le_of_not_gt hn))]

private noncomputable def drawWeighted : PMF (ℕ × ℕ) := drawEdge weightedEdges (by decide)

private theorem drawWeighted_left : drawWeighted (0, 1) = (2 : ℝ≥0∞) / 3 := by
  rw [drawWeighted, drawEdge_apply]
  rfl

private theorem drawWeighted_right : drawWeighted (1, 2) = (1 : ℝ≥0∞) / 3 := by
  rw [drawWeighted, drawEdge_apply]
  change (↑(1 : ℕ) : ℝ≥0∞) / 3 = 1 / 3
  rw [Nat.cast_one]

-- Both unlike ordered outcomes have the product mass, not zero as with a shared draw.
example : (drawWeighted.bind fun a => drawWeighted.bind fun b => PMF.pure (a, b))
    ((0, 1), (1, 2)) = ((2 : ℝ≥0∞) / 3) * (1 / 3) := by
  rw [Cslib.Probability.PMF.bind_pair_apply drawWeighted (fun _ => drawWeighted),
    drawWeighted_left, drawWeighted_right]

example : (drawWeighted.bind fun a => drawWeighted.bind fun b => PMF.pure (a, b))
    ((1, 2), (0, 1)) = ((1 : ℝ≥0∞) / 3) * (2 / 3) := by
  rw [Cslib.Probability.PMF.bind_pair_apply drawWeighted (fun _ => drawWeighted),
    drawWeighted_left, drawWeighted_right]

-- The unlike outcomes really can occur together.
example : 0 < (drawWeighted.bind fun a => drawWeighted.bind fun b => PMF.pure (a, b))
    ((0, 1), (1, 2)) := by
  rw [Cslib.Probability.PMF.bind_pair_apply drawWeighted (fun _ => drawWeighted),
    drawWeighted_left, drawWeighted_right]
  exact ENNReal.mul_pos (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
    (ENNReal.div_pos (by norm_num) (by norm_num)).ne'

private def weightedPath : State ℕ := ⟨List.range 3, weightedEdges⟩

private theorem weightedPath_valid : weightedPath.Valid := by
  constructor
  · decide
  · simp [weightedPath, weightedEdges]

-- A positive-probability contraction of the light edge leaves both parallel edges and lifts
-- a weight-two cut of the original path.
example : ∃ X ∈ (fastCut weightedPath weightedPath_valid).support,
    IsCut weightedPath X ∧ cutSize weightedPath.edges X = 2 := by
  let e := (1, 2)
  let s := contract weightedPath e
  let X := terminalCut s ∘ rename e.2 e.1
  have he : weightedPath.edges ≠ [] := by decide
  have hsmall : weightedPath.verts.length < 7 := by decide
  have hmem : X ∈ (fastCut weightedPath weightedPath_valid).support := by
    rw [fastCut.eq_def, dite_eq_right he, dite_eq_left hsmall]
    apply (PMF.mem_support_map_iff _ _ _).2
    refine ⟨(s, rename e.2 e.1), ?_, rfl⟩
    change (s, rename e.2 e.1) ∈ (contractSteps 1 weightedPath).support
    rw [contractSteps.eq_2]
    have hn : 0 < weightedPath.edges.length := by decide
    rw [dite_eq_left hn]
    apply (PMF.mem_support_bind_iff _ _ _).2
    refine ⟨e, ?_, ?_⟩
    · apply (PMF.mem_support_iff _ _).2
      change drawWeighted (1, 2) ≠ 0
      rw [drawWeighted_right]
      exact (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
    · apply (PMF.mem_support_map_iff _ _ _).2
      refine ⟨(s, id), ?_, rfl⟩
      rw [contractSteps.eq_1, PMF.mem_support_pure_iff]
  exact ⟨X, hmem, isCut_of_mem_fastCut weightedPath_valid (by decide) hmem, by decide⟩

private def two : State ℕ := ⟨[0, 1], [(0, 1), (0, 1), (1, 0)]⟩

private theorem two_valid : two.Valid := by
  constructor
  · decide
  · simp [two]

example : IsCut two (terminalCut two) := isCut_terminalCut two_valid (by decide)

example : cutSize two.edges (terminalCut two) = 3 :=
  cutSize_terminalCut_of_two two_valid (by decide)

-- Complementary cuts are different Boolean functions; both have weight three. A tie picks left.
example : lighterCut two (fun v => v == 0) (fun v => v == 1) = (fun v => v == 0) := by
  unfold lighterCut
  exact ite_eq_left (by decide)

private def isolated : State ℕ := ⟨List.range 7, []⟩

private theorem isolated_valid : isolated.Valid := by
  constructor
  · decide
  · simp [isolated]

-- Runs with no edges return an actual zero cut, not merely the number zero.
example : fastCut isolated isolated_valid = PMF.pure (terminalCut isolated) := by
  rw [fastCut.eq_def]
  rfl

example : IsCut isolated (terminalCut isolated) ∧
    cutSize isolated.edges (terminalCut isolated) = 0 :=
  ⟨isCut_terminalCut isolated_valid (by decide), rfl⟩

private def singleton : State ℕ := ⟨[0], []⟩

private theorem singleton_valid : singleton.Valid := by simp [State.Valid, singleton]

-- The law is defined without a two-vertex hypothesis, but this coloring is not a cut.
example : ∃ X ∈ (fastCut singleton singleton_valid).support, ¬ IsCut singleton X := by
  refine ⟨terminalCut singleton, ?_, by simp [IsCut, terminalCut, singleton]⟩
  rw [fastCut.eq_def]
  exact (PMF.mem_support_pure_iff _ _).2 rfl

#print axioms fastCutTarget_bounds
#print axioms drawEdge_apply
#print axioms Cslib.Probability.PMF.bind_pair_apply
#print axioms contractTo_spec
#print axioms contractTo_reaches_target
#print axioms fastCut
#print axioms isCut_of_mem_fastCut
#print axioms minCut_le_of_mem_fastCut

end Cslib.Algorithms.Lean.Karger
