/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal

/-!
# Local cycle witnesses for the image of a homology map

A section of the target homology is in the native image if on a cover it has source
cycle lifts whose images differ from chosen target representatives by local boundaries.
One can start with representatives on any covering sieve; neither those cycles nor the
source cycles or boundary witnesses need to exist globally.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf
attribute [local instance] ModuleCat.hasKernels_moduleCat

variable {K L : ShortComplex (SheafOfModules.{w} (underlyingRingSheaf J R))} (φ : K ⟶ L)

local notation "H" => ShortComplex.homologyMap φ
local notation "Z" => ShortComplex.cyclesMap φ

private theorem imageSection_iff_cokernel_zero (U : Cᵒᵖ) (s : L.homology.val.obj U) :
    (∃ t : (image H).val.obj U, (image.ι H).val.app U t = s) ↔
      (cokernel.π H).val.app U s = 0 := by
  let e := Abelian.imageIsoImage H
  let π := cokernel.π H
  let ev := SheafOfModules.evaluation (underlyingRingSheaf J R) U
  let : ev.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hι : e.hom ≫ image.ι H = kernel.ι π := Abelian.imageIsoImage_hom_comp_image_ι H
  constructor
  · rintro ⟨t, ht⟩
    have hz : image.ι H ≫ π = 0 := by
      apply (cancel_epi e.hom).1
      rw [← Category.assoc, hι, kernel.condition, comp_zero]
    exact (congrArg (π.val.app U) ht).symm.trans
      (congrArg (fun m : image H ⟶ cokernel H ↦ m.val.app U t) hz)
  · intro hs
    let ek := PreservesKernel.iso ev π ≪≫ ModuleCat.kernelIsoKer (ev.map π)
    let s' : (ev.map π).hom.ker := ⟨s, LinearMap.mem_ker.mpr hs⟩
    have hk : ek.inv ≫ ev.map (kernel.ι π) = ModuleCat.ofHom (ev.map π).hom.ker.subtype := by
      simp only [ek, Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι,
        ModuleCat.kernelIsoKer_inv_kernel_ι]
    let t : (kernel π).val.obj U := ek.inv s'
    exact ⟨e.hom.val.app U t,
      (congrArg (fun m : kernel π ⟶ L.homology ↦ m.val.app U t) hι).trans
        (congrArg (fun m : _ ⟶ ev.obj L.homology ↦ m s') hk)⟩

private theorem cokernel_zero_iff_cover (U : C) (s : L.homology.val.obj (op U)) :
    (cokernel.π H).val.app (op U) s = 0 ↔
      ∃ D : Sieve U, D ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), D i →
        ∃ a : K.homology.val.obj (op V), (H).val.app (op V) a = L.homology.val.map i.op s := by
  let F := (moduleSheafEquivalence J R).inverse
  let e := internalSheafifiedCokernelIso J R H
  let e' := F.preimageIso e
  let ev := SheafOfModules.evaluation (underlyingRingSheaf J R) (op U)
  have he : F.map e'.hom = e.hom := F.map_preimage _
  have hp : F.map (cokernel.π H ≫ e'.hom) = internalSheafifiedCokernelπ J R H :=
    (F.map_comp _ _).trans ((congrArg (F.map (cokernel.π H) ≫ ·) he).trans
      (internalSheafifiedCokernelIso_π J R H))
  have hr : (ev.mapIso e').toLinearEquiv ((cokernel.π H).val.app (op U) s) =
      (internalSheafifiedCokernelπ J R H).hom.hom.app (op U) s :=
    congrArg (fun m : F.obj L.homology ⟶ internalSheafifiedCokernel J R H ↦
      m.hom.hom.app (op U) s) hp
  rw [← internalSheafifiedCokernelπ_eq_zero_iff_exists_cover, ← hr]
  let v : ev.obj (cokernel H) := (cokernel.π H).val.app (op U) s
  let iso := (ev.mapIso e').toLinearEquiv
  change v = 0 ↔ iso v = 0
  exact ⟨fun h ↦ (congrArg iso h).trans (map_zero iso),
    fun h ↦ iso.injective (h.trans (map_zero iso).symm)⟩

private theorem homologyMap_class (U : Cᵒᵖ) (t : K.cycles.val.obj U) :
    (H).val.app U (K.homologyπ.val.app U t) = L.homologyπ.val.app U ((Z).val.app U t) :=
  congrArg (fun m : K.cycles ⟶ L.homology ↦ m.val.app U t) (ShortComplex.homologyπ_naturality φ)

/-- On a covering refinement of the given target cycle representatives, membership in the
actual native image is equivalent to having source cycle representatives whose images differ
from the chosen ones by boundaries on a further cover of each domain. All the witnesses
are sections of the actual cycles and of the first object of the target complex. -/
theorem homologyMap_image_iff_local_cycles {U : C} (s : L.homology.val.obj (op U))
    (S : Sieve U) (hS : S ∈ J U)
    (a : ∀ ⦃V : C⦄ (i : V ⟶ U), S i → L.cycles.val.obj (op V))
    (ha : ∀ ⦃V : C⦄ (i : V ⟶ U) (hi : S i),
      L.homologyπ.val.app (op V) (a i hi) = L.homology.val.map i.op s) :
    (∃ t : (image H).val.obj (op U), (image.ι H).val.app (op U) t = s) ↔
    ∃ D : Sieve U, D ∈ J U ∧ ∃ hDS : D ≤ S,
      ∀ ⦃V : C⦄ (i : V ⟶ U) (hi : D i), ∃ c : K.cycles.val.obj (op V),
        ∃ B : Sieve V, B ∈ J V ∧ ∀ ⦃X : C⦄ (j : X ⟶ V), B j →
          ∃ b : L.X₁.val.obj (op X), L.toCycles.val.app (op X) b =
            L.cycles.val.map j.op (a i (hDS _ hi) - (Z).val.app (op V) c) := by
  classical
  rw [imageSection_iff_cokernel_zero J R φ, cokernel_zero_iff_cover J R φ]
  constructor
  · rintro ⟨D, hD, hlift⟩
    have hlocal ⦃V : C⦄ (i : V ⟶ U) (hi : (D ⊓ S) i) :
        ∃ B : Sieve V, B ∈ J V ∧ ∀ ⦃X : C⦄ (j : X ⟶ V), B j →
          ∃ c : K.cycles.val.obj (op X),
            L.homologyπ.val.app (op X) ((Z).val.app (op X) c) =
              L.homology.val.map (j ≫ i).op s := by
      obtain ⟨t, ht⟩ := hlift i hi.1
      obtain ⟨B, hB, hcyc⟩ := internalHomologyπ_exists_local_cycles J R K V t
      refine ⟨B, hB, ?_⟩
      intro X j hj
      obtain ⟨c, hc⟩ := hcyc j hj
      exact ⟨c, (homologyMap_class J R φ (op X) c).symm.trans
        ((congrArg ((H).val.app (op X)) hc).trans
          ((PresheafOfModules.naturality_apply (H).val j.op t).trans
            ((congrArg (fun z : L.homology.val.obj (op V) ↦ L.homology.val.map j.op z)
              ht).trans (L.homology.val.map_comp_apply i.op j.op s).symm)))⟩
    let B : ∀ ⦃V : C⦄ ⦃i : V ⟶ U⦄, (D ⊓ S) i → Sieve V :=
      fun _ i hi ↦ (hlocal i hi).choose
    let A := Sieve.bind (D ⊓ S).arrows B
    have hA : A ≤ S := by
      rintro V _ ⟨W, j, i, hi, _, rfl⟩
      exact S.downward_closed hi.2 j
    refine ⟨A, J.bind_covering (J.intersection_covering hD hS)
      (fun _ i hi ↦ (hlocal i hi).choose_spec.1), hA, ?_⟩
    rintro X _ ⟨V, j, i, hi, hj, rfl⟩
    obtain ⟨c, hc⟩ := (hlocal i hi).choose_spec.2 j hj
    refine ⟨c, (internalHomologyπ_eq_zero_iff_local_boundaries J R L X _).1 ?_⟩
    change L.homologyπ.val.app (op X) (a (j ≫ i) _ - (Z).val.app (op X) c) = 0
    exact (map_sub (L.homologyπ.val.app (op X)).hom _ _).trans
      (sub_eq_zero.mpr ((ha (j ≫ i) _).trans hc.symm))
  · rintro ⟨D, hD, hDS, hlift⟩
    refine ⟨D, hD, ?_⟩
    intro V i hi
    obtain ⟨c, B, hB, hb⟩ := hlift i hi
    let t := a i (hDS _ hi)
    have hz := (internalHomologyπ_eq_zero_iff_local_boundaries J R L V
      (t - (Z).val.app (op V) c)).2 ⟨B, hB, hb⟩
    change L.homologyπ.val.app (op V) (t - (Z).val.app (op V) c) = 0 at hz
    have he := sub_eq_zero.mp ((map_sub (L.homologyπ.val.app (op V)).hom _ _).symm.trans hz)
    exact ⟨K.homologyπ.val.app (op V) c, (homologyMap_class J R φ (op V) c).trans
      (he.symm.trans (ha i (hDS _ hi)))⟩

end CategoryTheory.ModuleObj
