/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalCokernelLocalZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Sections of the image of a sheaf-module morphism

The native image sheaf, viewed as an internal module under the fixed-ring equivalence,
has at each stage the sections of the target whose image sieve is covering. Its inclusion
and restriction are the inclusion of these sections and the original restriction.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf ModuleCat.hasKernels_moduleCat

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf

variable {M N : SheafOfModules.{w} (S J R)} (f : M ⟶ N)

private def imageSectionIso (U : Cᵒᵖ) :
    (image f).val.obj U ≅ ↧((cokernel.π f).val.app U).hom.ker := by
  let ev := SheafOfModules.evaluation (S J R) U
  let : ev.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let p := cokernel.π f
  exact ev.mapIso (Abelian.imageIsoImage f).symm ≪≫
    PreservesKernel.iso ev p ≪≫ ModuleCat.kernelIsoKer (ev.map p)

private theorem imageSectionIso_val (U : Cᵒᵖ) (s : (image f).val.obj U) :
    (imageSectionIso J R f U |>.hom s).val = (image.ι f).val.app U s := by
  let ev := SheafOfModules.evaluation (S J R) U
  let : ev.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let p := cokernel.π f
  let a := Abelian.imageIsoImage f
  have ha : a.inv ≫ kernel.ι p = image.ι f := by
    rw [← Abelian.imageIsoImage_hom_comp_image_ι f]
    exact Iso.inv_hom_id_assoc a _
  have hk : (PreservesKernel.iso ev p).hom ≫ kernel.ι (ev.map p) = ev.map (kernel.ι p) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  let e := ev.mapIso a.symm ≪≫ PreservesKernel.iso ev p ≪≫ ModuleCat.kernelIsoKer (ev.map p)
  have h : e.hom ≫ ModuleCat.ofHom (ev.map p).hom.ker.subtype = ev.map (image.ι f) := by
    change (ev.map a.inv ≫ (PreservesKernel.iso ev p).hom ≫
      (ModuleCat.kernelIsoKer (ev.map p)).hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, hk,
      ← Functor.map_comp, ha]
  exact congrArg (fun k : ev.obj (image f) ⟶ ev.obj N ↦ k s) h

private theorem cokernelSection_eq_zero_iff (U : C) (s : N.val.obj (op U)) :
    (cokernel.π f).val.app (op U) s = 0 ↔
      Presheaf.imageSieve ((PresheafOfModules.toPresheaf (S J R).obj).map f.val)
        (U := U) s ∈ J U := by
  let F := (E J R).inverse
  let A := (PresheafOfModules.sheafification (𝟙 (S J R).obj)).obj (cokernel f.val)
  let e := internalSheafifiedCokernelIso J R f
  let q : cokernel f ⟶ A := F.preimage e.hom
  let q' : A ⟶ cokernel f := F.preimage e.inv
  have hq : F.map q = e.hom := F.map_preimage _
  have hq' : F.map q' = e.inv := F.map_preimage _
  have hcomp : cokernel.π f ≫ q = F.preimage (internalSheafifiedCokernelπ J R f) := by
    apply F.map_injective
    rw [F.map_comp, hq, F.map_preimage]
    exact internalSheafifiedCokernelIso_π J R f
  have hinv : q ≫ q' = 𝟙 _ := by
    apply F.map_injective
    rw [F.map_comp, hq, hq', F.map_id, e.hom_inv_id]
  have h := congrArg (fun k : N ⟶ A ↦ k.val.app (op U) s) hcomp
  have hp : q.val.app (op U) ((cokernel.π f).val.app (op U) s) =
      (internalSheafifiedCokernelπ J R f).hom.hom.app (op U) s := by
    refine h.trans ?_
    exact congrArg (fun k : F.obj N ⟶ F.obj A ↦ k.hom.hom.app (op U) s) (F.map_preimage _)
  refine Iff.trans ?_ (internalSheafifiedCokernelπ_eq_zero_iff_imageSieve_mem J R f U s)
  constructor
  · intro hz
    exact hp.symm.trans ((congrArg (q.val.app (op U)) hz).trans (map_zero (q.val.app (op U)).hom))
  · intro hz
    have ht := congrArg (fun k : cokernel f ⟶ cokernel f ↦
      k.val.app (op U) ((cokernel.π f).val.app (op U) s)) hinv
    change q'.val.app (op U) (q.val.app (op U) ((cokernel.π f).val.app (op U) s)) = _ at ht
    exact ht.symm.trans ((congrArg (q'.val.app (op U)) (hp.trans hz)).trans
      (map_zero (q'.val.app (op U)).hom))

/-- Sections of the actual image sheaf correspond to target sections with a covering image sieve. -/
def internalImageSections (U : C) : (image f).val.obj (op U) ≃
    {s : N.val.obj (op U) // Presheaf.imageSieve
      ((PresheafOfModules.toPresheaf (S J R).obj).map f.val) (U := U) s ∈ J U} :=
  (imageSectionIso J R f (op U)).toLinearEquiv.toEquiv.trans
    (Equiv.subtypeEquivRight fun s ↦
      (LinearMap.mem_ker : s ∈ ((cokernel.π f).val.app (op U)).hom.ker ↔
        (cokernel.π f).val.app (op U) s = 0).trans (cokernelSection_eq_zero_iff J R f U s))

/-- The forward section classifier evaluates the actual internal image inclusion. -/
theorem internalImageSections_val (U : C) (s : (image f).val.obj (op U)) :
    (internalImageSections J R f U s).val =
      ((E J R).inverse.map (image.ι f)).hom.hom.app (op U) s := by
  unfold internalImageSections
  exact imageSectionIso_val J R f (op U) s

/-- The section classifier restricts by the original restriction of target sections. The
covering witness for the restricted section comes from pulling back its image sieve. -/
theorem internalImageSections_restrict {U V : C} (i : V ⟶ U) (s : (image f).val.obj (op U)) :
    internalImageSections J R f V ((image f).val.map i.op s) =
      ⟨N.val.map i.op (internalImageSections J R f U s).val, by
        let p := (PresheafOfModules.toPresheaf (S J R).obj).map f.val
        let t := (internalImageSections J R f U s).val
        exact (Presheaf.pullback_imageSieve p t i) ▸
          J.pullback_stable i (internalImageSections J R f U s).property⟩ := by
  apply Subtype.ext
  let t : (image f).val.obj (op V) := (image f).val.map i.op s
  change (internalImageSections J R f V t).val =
    N.val.map i.op (internalImageSections J R f U s).val
  exact (internalImageSections_val J R f V t).trans
    ((PresheafOfModules.naturality_apply (image.ι f).val i.op s).trans
      (congrArg (fun x : N.val.obj (op U) ↦ N.val.map i.op x)
        (internalImageSections_val J R f U s).symm))

/-- A locally liftable target section has a unique lift to the native image sheaf. -/
theorem existsUnique_internalImageSection (U : C) (s : N.val.obj (op U))
    (hs : Presheaf.imageSieve ((PresheafOfModules.toPresheaf (S J R).obj).map f.val)
      (U := U) s ∈ J U) :
    ∃! t : (image f).val.obj (op U), (image.ι f).val.app (op U) t = s := by
  let e := internalImageSections J R f U
  let t := e.symm ⟨s, hs⟩
  refine ⟨t, (internalImageSections_val J R f U t).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)), ?_⟩
  intro y hy
  apply e.injective
  apply Subtype.ext
  exact (internalImageSections_val J R f U y).trans
    (hy.trans (congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)).symm)

end CategoryTheory.ModuleObj
