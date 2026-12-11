/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ToricComplex.CoordinateSubcomplex

/-! # Two coordinate tori in the three-torus -/

noncomputable section

open Set Convexity AlgebraicTopology.CoordinateTorus

namespace CoordinateTorusTest

-- Keep 01 and 02, but omit 12 and the three-cell, as in Example 3.23.
private def fork : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ (1 ∉ s ∨ 2 ∉ s)}
  isRelLowerSet_faces := fun {_} ⟨h, h'⟩ => ⟨h, fun _ hsub hn =>
    ⟨hn, h'.imp (fun h₁ x => h₁ (hsub x)) (fun h₂ x => h₂ (hsub x))⟩⟩

private lemma fork_carrier (x : UnitAddTorus (Fin 3)) : x ∈ carrier fork ↔ x 1 = 0 ∨ x 2 = 0 := by
  change (support x = ∅ ∨ (support x).Nonempty ∧ (1 ∉ support x ∨ 2 ∉ support x)) ↔ _
  by_cases h : support x = ∅
  · have h₁ : 1 ∉ support x := by simp [h]
    simp only [mem_support, not_not] at h₁
    simp [h, h₁]
  · simp [h, Finset.nonempty_iff_ne_empty]

-- The two coordinate subtori, including their shared circle, occur with their actual topology.
example : (classification fork).val =
    closure (cell ({0, 1} : Finset (Fin 3))) ∪ closure (cell ({0, 2} : Finset (Fin 3))) := by
  rw [classification_val, closure_cell, closure_cell]
  ext x; rw [fork_carrier]
  have h₁ : support x ⊆ ({0, 1} : Finset (Fin 3)) ↔ x 2 = 0 := by
    constructor
    · intro h; by_contra hn; simpa using h (mem_support.mpr hn)
    · intro h i hi; fin_cases i <;> simp_all
  have h₂ : support x ⊆ ({0, 2} : Finset (Fin 3)) ↔ x 1 = 0 := by
    constructor
    · intro h; by_contra hn; simpa using h (mem_support.mpr hn)
    · intro h i hi; fin_cases i <;> simp_all
  exact or_comm.trans (or_congr h₁.symm h₂.symm)

private abbrev midpoint (i j : Fin 3) : StdSimplex ℝ (Fin 3) :=
  StdSimplex.subBarycenter {i, j} (by simp)

-- At ε=1/2 the midpoint of a retained edge is in the toric subspace and the midpoint of
-- the omitted edge is not. On the latter, both active circle coordinates are 1/4 modulo 1.
example : slice (1 / 2) (midpoint 0 2) ∈ carrier fork ∧
    slice (1 / 2) (midpoint 1 2) ∉ carrier fork ∧
    (slice (1 / 2) (midpoint 1 2)) 2 = (((1 / 4 : ℝ)) : UnitAddCircle) := by
  have h : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨(slice_subBarycenter_mem fork h _ _).mpr ?_, ?_, ?_⟩
  · exact ⟨by simp, Or.inl (by decide)⟩
  · intro hx
    obtain ⟨_, hbad⟩ := (slice_subBarycenter_mem fork h _ _).mp hx
    rcases hbad with h' | h' <;> exact h' (by decide)
  · apply congrArg ((↑) : ℝ → UnitAddCircle)
    norm_num [midpoint, StdSimplex.weights_subBarycenter, Finsupp.single_apply]

-- The characteristic interval of a single coordinate cell is not a closed embedded
-- interval: both endpoints go to the vertex, although its midpoint is in the open cell.
example (s : Finset (Fin 3)) (hs : s.Nonempty) :
    cubeMap s (fun _ => ⟨0, by simp⟩) = cubeMap s (fun _ => ⟨1, by simp⟩) ∧
      (cellChart s (fun _ => ⟨1 / 2, by constructor <;> norm_num⟩)).val ≠ 0 := by
  constructor
  · funext i; by_cases hi : i ∈ s
    · have a := cubeMap_active s (fun _ => ⟨0, by simp⟩) ⟨i, hi⟩
      have b := cubeMap_active s (fun _ => ⟨1, by simp⟩) ⟨i, hi⟩
      exact a.trans ((AddCircle.coe_zero _).trans ((AddCircle.coe_period _).symm.trans b.symm))
    · simp [cubeMap_inactive _ _ hi]
  · let v := cellChart s (fun _ => ⟨1 / 2, by constructor <;> norm_num⟩)
    have h : support v.val = s := v.property
    intro hz; change v.val = 0 at hz
    rw [hz, support_zero] at h; exact hs.ne_empty h.symm

-- At scale one distinct simplex vertices project to the same basepoint, so the strict
-- upper bound in the embedding theorem cannot simply be replaced by a weak bound.
example : ¬Function.Injective (slice (ι := Fin 3) 1) := by
  intro hi
  have verts (i : Fin 3) : slice 1 (StdSimplex.single i) = 0 := by
    funext j
    change (((1 * (StdSimplex.single i : StdSimplex ℝ _).weights j : ℝ)) : UnitAddCircle) = 0
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  have h := hi ((verts 0).trans (verts 1).symm)
  have := congrArg (fun z : StdSimplex ℝ (Fin 3) => z.weights 0) h
  norm_num [Finsupp.single_apply] at this

end CoordinateTorusTest
