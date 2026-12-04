/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Manifold regularity and open subsets

For charted spaces over a nontrivially normed field, manifold differentiability into an open
subset is equivalent to differentiability after its inclusion. Restricting the source to an
open subset preserves and reflects differentiability at its points. The native inverse of an
inclusion between opens is `C^∞` on its open image. The chart models and all carrier universes
are independent; neither finite dimensionality nor completeness is required.
-/

@[expose] public section

open TopologicalSpace
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' H H' M M' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- For charted spaces with models `I` and `I'` over `𝕜`, a map into an open subset `U` is
manifold differentiable exactly when its composite with the inclusion `U → M'` is. -/
@[simp]
lemma MDifferentiable.subtypeVal_comp_iff (U : Opens M') (f : M → U) :
    MDifferentiable I I' (Subtype.val ∘ f) ↔ MDifferentiable I I' f := by
  simp only [MDifferentiable]
  apply forall_congr'
  intro x
  change ChartedSpace.LiftPropAt _ (Subtype.val ∘ f) x ↔
    ChartedSpace.LiftPropAt _ f x
  unfold ChartedSpace.LiftPropAt
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x

/-- For charted spaces with models `I` and `I'` over `𝕜`, restricting `f : M → M'` to an
open subset `U` preserves and reflects manifold differentiability at every `x : U`. -/
lemma mdifferentiableAt_subtype_iff (U : Opens M) (f : M → M') (x : U) :
    MDifferentiableAt I I' (fun y : U ↦ f y) x ↔ MDifferentiableAt I I' f x := by
  unfold MDifferentiableAt
  exact (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x).symm

/-- For opens `U ≤ V` of any charted space with model `I` over `𝕜`, the native inverse of
the inclusion `U → V` is `C^∞` as a map from its open range to `U`. -/
lemma contMDiff_inclusion_inverse {U V : Opens M} (h : U ≤ V) :
    let e := Opens.isOpenEmbedding_of_le h
    let W : Opens V := ⟨Set.range (Opens.inclusion h), e.isOpen_range⟩
    ContMDiff (M := W) (M' := U) I I ∞ e.toHomeomorph.symm := by
  let e := Opens.isOpenEmbedding_of_le h
  let W : Opens V := ⟨Set.range (Opens.inclusion h), e.isOpen_range⟩
  apply (ContMDiff.subtypeVal_comp_iff (M := W) U e.toHomeomorph.symm).mp
  convert (contMDiff_subtype_val (I := I) (U := V)).comp
    (contMDiff_subtype_val (I := I) (U := W)) using 1
  funext y
  exact congrArg (fun z : Set.range (Opens.inclusion h) ↦ z.1.1)
    (e.toHomeomorph.apply_symm_apply y)
