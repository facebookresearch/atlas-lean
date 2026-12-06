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
# Local representatives of the native sheaf-module coimage

The native coimage projection, transported to internal modules, has source representatives
locally on a covering sieve. Two representatives give the same class precisely when their
difference locally comes from the native kernel. The coimage-to-image comparison reads
these representatives by the original section map.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf

variable {M N : SheafOfModules.{w} (S J R)} (f : M ⟶ N)

/-- Apply the native internalized coimage projection, its comparison to the abelian image,
and the image inclusion: on sections this is exactly the original map. -/
theorem internalCoimageπ_image_readback (U : Cᵒᵖ) (s : M.val.obj U) :
    ((E J R).inverse.map (Abelian.image.ι f)).hom.hom.app U
      (((E J R).inverse.map (Abelian.coimageIsoImage f).hom).hom.hom.app U
        (((E J R).inverse.map (Abelian.coimage.π f)).hom.hom.app U s)) = f.val.app U s := by
  let F := (E J R).inverse
  have h : F.map (Abelian.coimage.π f) ≫
      F.map (Abelian.coimageIsoImage f).hom ≫ F.map (Abelian.image.ι f) = F.map f := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Abelian.coimage_image_factorisation f)
  exact congrArg (fun k : F.obj M ⟶ F.obj N ↦ k.hom.hom.app U s) h

private def coimageSheafificationIso : Abelian.coimage f ≅
    (PresheafOfModules.sheafification (𝟙 (S J R).obj)).obj (cokernel (kernel.ι f).val) :=
  (E J R).inverse.preimageIso (internalSheafifiedCokernelIso J R (kernel.ι f))

private theorem coimageSheafificationIso_π (U : Cᵒᵖ) (s : M.val.obj U) :
    (coimageSheafificationIso J R f).hom.val.app U ((Abelian.coimage.π f).val.app U s) =
      (CategoryTheory.toSheafify J (cokernel (kernel.ι f).val).presheaf).app U
        ((cokernel.π (kernel.ι f).val).app U s) := by
  let F := (E J R).inverse
  let e := internalSheafifiedCokernelIso J R (kernel.ι f)
  have hp : F.map (Abelian.coimage.π f) ≫ F.map (coimageSheafificationIso J R f).hom =
      internalSheafifiedCokernelπ J R (kernel.ι f) := by
    have he : F.map (coimageSheafificationIso J R f).hom = e.hom := F.map_preimage _
    exact (congrArg (F.map (Abelian.coimage.π f) ≫ ·) he).trans
      (internalSheafifiedCokernelIso_π J R (kernel.ι f))
  exact (congrArg (fun k : F.obj M ⟶ internalSheafifiedCokernel J R (kernel.ι f) ↦
    k.hom.hom.app U s) hp).trans (internalSheafifiedCokernelπ_apply J R (kernel.ι f) U s)

/-- Every section of the native coimage has actual source representatives on a covering
sieve, under the transported coimage projection. -/
theorem internalCoimageπ_exists_local_sections (U : C) (z : (Abelian.coimage f).val.obj (op U)) :
    ∃ K : Sieve U, K ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), K i →
      ∃ s : M.val.obj (op V),
        ((E J R).inverse.map (Abelian.coimage.π f)).hom.hom.app (op V) s =
          (Abelian.coimage f).val.map i.op z := by
  let Q := cokernel (kernel.ι f).val
  let η := CategoryTheory.toSheafify J Q.presheaf
  let e := coimageSheafificationIso J R f
  let z' := e.hom.val.app (op U) z
  have hη : Presheaf.IsLocallySurjective J η := (J.W_toSheafify Q.presheaf).isLocallySurjective
  refine ⟨Presheaf.imageSieve η (U := U) z', hη.imageSieve_mem z', ?_⟩
  intro V i hi
  obtain ⟨q, hq⟩ := hi
  let eq := presheafCokernelSectionEquiv J R (kernel.ι f) (op V)
  let : Module ((S J R).obj.obj (op V)) (M.val.obj (op V)) := (M.val.obj (op V)).isModule
  obtain ⟨s, hs⟩ := ((kernel.ι f).val.app (op V)).hom.range.mkQ_surjective (eq q)
  have hclass : (cokernel.π (kernel.ι f).val).app (op V) s = q :=
    eq.injective ((presheafCokernelSectionEquiv_π J R (kernel.ι f) (op V) s).trans hs)
  refine ⟨s, ?_⟩
  let ev := SheafOfModules.evaluation (S J R) (op V)
  apply (ev.mapIso e).toLinearEquiv.injective
  exact (coimageSheafificationIso_π J R f (op V) s).trans
    ((congrArg (fun x : Q.obj (op V) ↦ η.app (op V) x) hclass).trans
      (hq.trans (PresheafOfModules.naturality_apply e.hom.val i.op z).symm))

/-- Two source sections have equal coimage classes precisely when their difference locally
lifts through the actual kernel inclusion. The preimages are sections of the native kernel,
not chosen representatives of an objectwise quotient. -/
theorem internalCoimageπ_eq_iff_local_kernel (U : C) (s t : M.val.obj (op U)) :
    ((E J R).inverse.map (Abelian.coimage.π f)).hom.hom.app (op U) s =
      ((E J R).inverse.map (Abelian.coimage.π f)).hom.hom.app (op U) t ↔
    ∃ K : Sieve U, K ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), K i →
      ∃ k : (kernel f).val.obj (op V),
        (kernel.ι f).val.app (op V) k = M.val.map i.op (s - t) := by
  let e := coimageSheafificationIso J R f
  let ev := SheafOfModules.evaluation (S J R) (op U)
  let l := (Abelian.coimage.π f).val.app (op U)
  let p := internalSheafifiedCokernelπ J R (kernel.ι f)
  have h : (ev.mapIso e).toLinearEquiv (l (s - t)) = p.hom.hom.app (op U) (s - t) :=
    (coimageSheafificationIso_π J R f (op U) (s - t)).trans
      (internalSheafifiedCokernelπ_apply J R (kernel.ι f) (op U) (s - t)).symm
  have hz := map_zero (ev.mapIso e).toLinearEquiv
  refine Iff.trans ?_ (internalSheafifiedCokernelπ_eq_zero_iff_exists_cover
    J R (kernel.ι f) U (s - t))
  change l s = l t ↔ _
  constructor
  · intro he
    have hd : l (s - t) = 0 := (map_sub l.hom s t).trans (sub_eq_zero.mpr he)
    exact h.symm.trans ((congrArg (ev.mapIso e).toLinearEquiv hd).trans hz)
  · intro he
    have hd := (ev.mapIso e).toLinearEquiv.injective (h.trans (he.trans hz.symm))
    exact sub_eq_zero.mp ((map_sub l.hom s t).symm.trans hd)

end CategoryTheory.ModuleObj
