/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Manifold.OpenSubset
import Mathlib.Tactic.NormNum

/-! # Open-subset regularity consumers -/

noncomputable section
open TopologicalSpace
open scoped ContDiff

namespace OpenSubsetTests

section Generality
variable {𝕜 E E' H H' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace H M] [ChartedSpace H' M']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
example (U : Opens M') (f : M → U) (h : MDifferentiable I I' f) :
    MDifferentiable I I' (Subtype.val ∘ f) := (MDifferentiable.subtypeVal_comp_iff U f).mpr h
example (U : Opens M') (f : M → U) (h : MDifferentiable I I' (Subtype.val ∘ f)) :
    MDifferentiable I I' f := (MDifferentiable.subtypeVal_comp_iff U f).mp h
example (U : Opens M) (f : M → M') (x : U)
    (h : MDifferentiableAt I I' (fun y : U ↦ f y) x) : MDifferentiableAt I I' f x :=
  (mdifferentiableAt_subtype_iff U f x).mp h
example (U : Opens M) (f : M → M') (x : U) (h : MDifferentiableAt I I' f x) :
    MDifferentiableAt I I' (fun y : U ↦ f y) x :=
  (mdifferentiableAt_subtype_iff U f x).mpr h
end Generality

private def interval : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
private def largeInterval : Opens ℝ := ⟨Set.Ioo (-2) 2, isOpen_Ioo⟩
private lemma contained : interval ≤ largeInterval := by
  intro x hx
  exact ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num)⟩

private instance : Nonempty interval := ⟨⟨0, by
  change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
  norm_num⟩⟩

example :
    let e := Opens.isOpenEmbedding_of_le contained
    let W : Opens largeInterval := ⟨Set.range (Opens.inclusion contained), e.isOpen_range⟩
    ContMDiff (M := W) (M' := interval) (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) ∞ e.toHomeomorph.symm :=
  (Opens.isLocalDiffeomorph_inclusion contained).contMDiff_toHomeomorph_symm
    (Opens.isOpenEmbedding_of_le contained)

private def half : interval := ⟨1 / 2, by
  change (-1 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
  norm_num⟩

example : (Opens.isOpenEmbedding_of_le contained).toHomeomorph.symm
    ⟨Opens.inclusion contained half, ⟨half, rfl⟩⟩ = half :=
  (Opens.isOpenEmbedding_of_le contained).toHomeomorph.symm_apply_apply half

example : ((Opens.isOpenEmbedding_of_le contained).toHomeomorph.symm
    ⟨Opens.inclusion contained half, ⟨half, rfl⟩⟩ : ℝ) = 1 / 2 :=
  congrArg Subtype.val ((Opens.isOpenEmbedding_of_le contained).toHomeomorph.symm_apply_apply half)

example (y : Set.range (Opens.inclusion contained)) :
    Opens.inclusion contained ((Opens.isOpenEmbedding_of_le contained).toHomeomorph.symm y) =
      y.1 :=
  congrArg Subtype.val ((Opens.isOpenEmbedding_of_le contained).toHomeomorph.apply_symm_apply y)

#print axioms MDifferentiable.subtypeVal_comp_iff
#print axioms mdifferentiableAt_subtype_iff
#print axioms TopologicalSpace.Opens.isLocalDiffeomorph_inclusion
#print axioms IsLocalDiffeomorph.contMDiff_toHomeomorph_symm

end OpenSubsetTests
