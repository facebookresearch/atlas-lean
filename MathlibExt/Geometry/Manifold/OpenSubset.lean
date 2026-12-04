/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import MathlibExt.Geometry.Manifold.LocalDiffeomorphInverse
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Manifold regularity and open subsets

For charted spaces over a nontrivially normed field, manifold differentiability into an open
subset is equivalent to differentiability after its inclusion. Restricting the source to an
open subset preserves and reflects differentiability at its points. Inclusions between opens
are local smooth diffeomorphisms. For a nonempty source, an open embedding that is a local smooth
diffeomorphism has a smooth inverse on its open range, with independent models and carrier
universes. Neither finite dimensionality nor completeness is required.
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

/-- Inclusion between opens of a charted space is a local smooth diffeomorphism, with the
inherited charts and model `I`. -/
lemma TopologicalSpace.Opens.isLocalDiffeomorph_inclusion {U V : Opens M} (h : U ≤ V) :
    IsLocalDiffeomorph I I ∞ (Opens.inclusion h) := by
  intro x
  let _ : Nonempty U := ⟨x⟩
  let he := Opens.isOpenEmbedding_of_le h
  let e := he.toOpenPartialHomeomorph (Opens.inclusion h)
  let W : Opens V := ⟨Set.range (Opens.inclusion h), he.isOpen_range⟩
  have hrestrict : ContMDiff (M := W) (M' := U) I I ∞ (fun y : W ↦ e.symm y.1) := by
    apply (ContMDiff.subtypeVal_comp_iff (M := W) U _).mp
    convert (contMDiff_subtype_val (I := I) (U := V)).comp
      (contMDiff_subtype_val (I := I) (U := W)) using 1
    funext y
    exact congrArg Subtype.val (he.toOpenPartialHomeomorph_right_inv
      (Opens.inclusion h) y.2)
  let p : PartialDiffeomorph I I U V ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (contMDiff_inclusion (I := I) h).contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      have htarget : e.target = Set.range (Opens.inclusion h) := by
        simp only [e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      have hy' : y ∈ Set.range (Opens.inclusion h) := htarget ▸ hy
      exact ((contMDiffAt_subtype_iff (I := I) (I' := I) (U := W) (f := e.symm)
        (x := ⟨y, hy'⟩)).mp (hrestrict ⟨y, hy'⟩)).contMDiffWithinAt }
  exact PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := U) (N := V)
    (n := ∞) p (Set.mem_univ x)

/-- For an injective local smooth diffeomorphism with open-embedding certificate `he`, the
inverse homeomorphism from its open range is intrinsically smooth. The source is nonempty;
models and carrier universes are independent. -/
lemma IsLocalDiffeomorph.contMDiff_toHomeomorph_symm {f : M → M'} [Nonempty M]
    (hf : IsLocalDiffeomorph I I' ∞ f) (he : Topology.IsOpenEmbedding f) :
    let W : Opens M' := ⟨Set.range f, he.isOpen_range⟩
    ContMDiff (M := W) (M' := M) I' I ∞ he.toHomeomorph.symm := by
  let W : Opens M' := ⟨Set.range f, he.isOpen_range⟩
  have h := (hf.contMDiffOn_invFun_range he.injective).comp_contMDiff
    (contMDiff_subtype_val (I := I') (U := W)) (fun x : W ↦ x.2)
  apply h.congr
  intro x
  apply he.injective
  exact (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply x)).trans
    (Function.invFun_eq x.2).symm
