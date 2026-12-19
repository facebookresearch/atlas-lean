/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.PolygonalCircle
import Mathlib.Tactic.NormNum

open PolygonalCircle
open scoped BigOperators

noncomputable section

namespace PolygonalCircleTest

local notation "𝕋" => AddCircle (1 : ℝ)

-- The three edges do not fill a triangle, even though its vertices are pairwise adjacent.
example : ({0, 1, 2} : Finset (ZMod 3)) ∉ (polygon 3).faces ∧
    {0, 2} ∈ (polygon 3).faces ∧ Nat.card {s : Finset (ZMod 3) //
      s ∈ (polygon 3).faces ∧ s.card = 2} = 3 := by
  refine ⟨?_, ?_, card_edges (by decide)⟩
  · change ¬ (_ ∧ ∃ j : ZMod 3, {0, 1, 2} ⊆ ({j, j+1} : Finset _))
    decide
  · exact ⟨by simp, 2, by decide⟩

-- The affine realization starts at 2/3 rather than at the distinguished basepoint.
-- Each edge runs backward, including the seam. A loop of winding -3 then winds +6.
private def backwards : Map 6 3 := Map.ofTrace (by decide) (fun i => (5 : ℤ) - i)
  (by decide) (by intro i _; simp)

private lemma backwards_degree : backwards.degree = -2 := by
  have e := Map.ofTrace_degree_mul (n := 3) (m := 6) (by decide) (by decide)
    (fun i => (5 : ℤ) - i) (by decide) (by intro i _; simp)
  change backwards.degree * 3 = (5 - 6) - (5 - 0) at e
  omega

example : AddCircle.windingNumber (FundamentalGroup.map (backwards.realization (by decide)) _
    (.fromPath (.mk (AddCircle.zsmulLoop 1 0 (-3))))) = 6 ∧
    backwards.realization (by decide) (((1 / 12 : ℝ)) : 𝕋) = ((1 / 2 : ℝ) : 𝕋) := by
  constructor
  · rw [backwards.winding_map, AddCircle.windingNumber_zsmulLoop, backwards_degree]; decide
  · have edge := backwards.realization_edge (by decide) (j := 0) (by decide) (t := 1 / 2)
      (by norm_num) (by norm_num)
    have st : backwards.step 0 = -1 := by
      rw [backwards, Map.ofTrace_step (hn := by decide) (hi := by decide)]; decide
    have v : (backwards.vertex ((0 : ℕ) : ZMod 6)).val = 2 := by
      rw [backwards, Map.ofTrace_vertex]; decide
    rw [st, v] at edge; norm_num at edge ⊢; exact edge

-- A triangle target needs at least six source edges for two turns; the bound works in both
-- directions, and padding with three collapsed edges does not change the attainable degree.
example : (¬ ∃ f : Map 5 3, f.degree = -2) ∧ (∃ f : Map 9 3, f.degree = 2) := by
  rw [Map.exists_degree_iff (by decide) (by decide), Map.exists_degree_iff (by decide) (by decide)]
  decide

-- An explicit folded edge and a collapsed edge, with a nonconstant degree-zero realization.
private def hill : ℕ → ℤ := fun i => if i = 1 then 1 else 0
private def folded : Map 4 3 := Map.ofTrace (by decide) hill (by decide) (by
  intro i _; unfold hill; split_ifs <;> decide)

example : folded.degree = 0 ∧ folded.realization (by decide) ((3 / 8 : ℝ) : 𝕋) =
    ((1 / 6 : ℝ) : 𝕋) ∧ folded.realization (by decide) ((5 / 8 : ℝ) : 𝕋) = 0 := by
  have e := Map.ofTrace_degree_mul (n := 3) (m := 4) (by decide) (by decide) hill (by decide)
    (by intro i _; unfold hill; split_ifs <;> decide)
  change folded.degree * 3 = (0 : ℤ) - 0 at e
  refine ⟨by omega, ?_, ?_⟩
  · have h := folded.realization_edge (by decide) (j := 1) (by decide) (t := 1 / 2)
      (by norm_num) (by norm_num)
    have hs : folded.step 1 = -1 := by
      rw [folded, Map.ofTrace_step (hn := by decide) (hi := by decide)]; decide
    have hv : (folded.vertex ((1 : ℕ) : ZMod 4)).val = 1 := by
      rw [folded, Map.ofTrace_vertex]; decide
    rw [hs, hv] at h; norm_num at h ⊢; exact h
  · have h := folded.realization_edge (by decide) (j := 2) (by decide) (t := 1 / 2)
      (by norm_num) (by norm_num)
    have hs : folded.step 2 = 0 := by
      rw [folded, Map.ofTrace_step (hn := by decide) (hi := by decide)]; decide
    have hv : (folded.vertex ((2 : ℕ) : ZMod 4)).val = 0 := by
      rw [folded, Map.ofTrace_vertex]; decide
    rw [hs, hv] at h; norm_num at h ⊢; exact h

-- At equality, getting the degree right is not enough: even a single pause is impossible.
example (f : Map 12 4) (h : f.degree = -3) : ∀ i < 12, f.step i = -1 := by
  intro i hi
  exact (f.steps_of_sharp (by simp [h]) (by rw [h]; decide) hi).trans
    (by rw [h]; decide)

end PolygonalCircleTest
