/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Local finite-support representatives in sheaf module coproducts

A section of a coproduct of sheaves of modules is locally the image of a finite-support
family. The map from such families is the evaluation of the presheaf coproduct followed
by its comparison with the underlying presheaf of the sheaf coproduct. Its restriction to
each summand is the actual coproduct injection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite DirectSum

namespace SheafOfModules

universe u v w z

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} [HasWeakSheafify J AddCommGrpCat.{z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  {ι : Type z} (F : ι → SheafOfModules.{z} R)

local notation "G" => SheafOfModules.forget R
local notation "P" => (fun i ↦ Functor.obj G (F i))

/-- The comparison from the presheaf coproduct to the underlying presheaf of the sheaf
coproduct is induced by the actual sheaf injections. -/
def coproductPresheafComparison : (∐ P) ⟶ (∐ F).val :=
  Sigma.desc (fun i ↦ (Sigma.ι F i).val)

@[reassoc (attr := simp)]
theorem ι_coproductPresheafComparison (i : ι) :
    Sigma.ι P i ≫ coproductPresheafComparison F = (Sigma.ι F i).val :=
  Sigma.ι_comp_desc _ i

open PresheafOfModules in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison is locally surjective, since it is the associated-sheaf unit followed
by the underlying map of an isomorphism. -/
theorem isLocallySurjective_coproductPresheafComparison :
    Presheaf.IsLocallySurjective J ((toPresheaf R.obj).map (coproductPresheafComparison F)) := by
  let L := sheafification (𝟙 R.obj)
  let adj := sheafificationAdjunction (𝟙 R.obj)
  let e := PreservesCoproduct.iso L P
  let t := Sigma.mapIso (f := fun i ↦ L.obj (P i)) (g := F)
    (fun i ↦ asIso (adj.counit.app (F i)))
  let h : L.obj (∐ P) ≅ ∐ F := e.trans t
  have hι (i : ι) : L.map (Sigma.ι P i) ≫ h.hom =
      adj.counit.app (F i) ≫ Sigma.ι F i := by
    change L.map (Sigma.ι P i) ≫ e.hom ≫ t.hom = _
    rw [← Category.assoc]
    have he : L.map (Sigma.ι P i) ≫ e.hom = Sigma.ι (fun j ↦ L.obj (P j)) i :=
      (isColimitOfHasCoproductOfPreservesColimit L P).comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit _) (Discrete.mk i)
    rw [he]
    exact Sigma.ι_mapIso_hom _ i
  let T := toPresheaf R.obj
  have hu : T.map (coproductPresheafComparison F) = T.map (adj.homEquiv _ _ h.hom) := by
    apply (isColimitOfPreserves T (colimit.isColimit (Discrete.functor P))).hom_ext
    rintro ⟨i⟩
    change T.map (Sigma.ι P i) ≫ _ = T.map (Sigma.ι P i) ≫ _
    rw [← T.map_comp, ← T.map_comp, ι_coproductPresheafComparison,
      ← adj.homEquiv_naturality_left, hι, adj.homEquiv_naturality_right]
    let B := G ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    have hc : adj.homEquiv (B.obj (F i)) (F i) (adj.counit.app (F i)) = 𝟙 _ :=
      (adj.homEquiv _ _).symm.injective (by
        rw [Equiv.symm_apply_apply, adj.homEquiv_symm_id])
    exact (congrArg (fun m : B.obj (F i) ⟶ B.obj (∐ F) ↦ T.map m)
      ((congrArg (· ≫ B.map (Sigma.ι F i)) hc).trans (Category.id_comp _))).symm
  change Presheaf.IsLocallySurjective J (T.map (coproductPresheafComparison F))
  rw [hu, sheafificationAdjunction_homEquiv_apply, toPresheaf_map_sheafificationHomEquiv_def]
  let k := (sheafToPresheaf J AddCommGrpCat).map ((SheafOfModules.toSheaf R).map h.hom)
  have : IsIso k := inferInstance
  exact Presheaf.isLocallySurjective_comp J (CategoryTheory.toSheafify J (∐ P).presheaf) k

variable [DecidableEq ι]

local notation "E[" U "]" => PresheafOfModules.evaluation (ObjectProperty.FullSubcategory.obj R) U
local notation "V[" U "]" => (fun i ↦ Functor.obj E[U] (Functor.obj G (F i)))

/-- The native identification of the evaluated presheaf coproduct with the module direct
sum at a stage. -/
def presheafCoproductDirectSumIso (U : Cᵒᵖ) :
    (∐ P).obj U ≅ ModuleCat.of (R.obj.obj U) (⨁ i, V[U] i) :=
  PreservesCoproduct.iso (PresheafOfModules.evaluation R.obj U) P ≪≫
    ModuleCat.coprodIsoDirectSum V[U]

/-- The image of a finite-support family in the actual coproduct at a stage. -/
def coproductSectionMap (U : Cᵒᵖ) :
    (⨁ i, V[U] i) →ₗ[R.obj.obj U] (∐ F).val.obj U :=
  ((presheafCoproductDirectSumIso F U).inv ≫ (coproductPresheafComparison F).app U).hom

/-- A one-entry family maps by the actual sheaf coproduct injection. -/
@[simp]
theorem coproductSectionMap_lof (U : Cᵒᵖ) (i : ι) (x : (F i).val.obj U) :
    coproductSectionMap F U (DirectSum.lof (R.obj.obj U) ι (fun j ↦ V[U] j) i x) =
      (Sigma.ι F i).val.app U x := by
  have h : ModuleCat.ofHom (DirectSum.lof (R.obj.obj U) ι (fun j ↦ V[U] j) i) ≫
      (presheafCoproductDirectSumIso F U).inv = E[U].map (Sigma.ι P i) := by
    change _ ≫ (ModuleCat.coprodIsoDirectSum V[U]).inv ≫
      (PreservesCoproduct.iso E[U] P).inv = _
    rw [← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
    exact ι_comp_sigmaComparison E[U] P i
  have hi := congrArg (fun m : (F i).val.obj U ⟶ (∐ F).val.obj U ↦ m x)
    ((congrArg (· ≫ (coproductPresheafComparison F).app U) h).trans
      (congrArg (fun m : P i ⟶ (∐ F).val ↦ m.app U) (ι_coproductPresheafComparison F i)))
  exact hi

/-- On a covering sieve, the restriction of a sheaf coproduct section is the image of
an actual finite-support family of sections of the summands at that stage. -/
theorem exists_coproductSection_local_directSum {U : C} (x : (∐ F).val.obj (op U)) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃W : C⦄ (f : W ⟶ U), S f →
      ∃ a : ⨁ i, V[op W] i, coproductSectionMap F (op W) a = (∐ F).val.map f.op x := by
  let m := (PresheafOfModules.toPresheaf R.obj).map (coproductPresheafComparison F)
  let := isLocallySurjective_coproductPresheafComparison F
  refine ⟨Presheaf.imageSieve m x, Presheaf.imageSieve_mem J m x, ?_⟩
  intro W f hf
  obtain ⟨y, hy⟩ := hf
  let e := presheafCoproductDirectSumIso F (op W)
  refine ⟨e.hom y, ?_⟩
  change (coproductPresheafComparison F).app (op W) (e.inv (e.hom y)) = _
  exact (congrArg (fun m : (∐ P).obj (op W) ⟶ (∐ F).val.obj (op W) ↦ m y)
    (congrArg (· ≫ (coproductPresheafComparison F).app (op W)) e.hom_inv_id)).trans hy

end SheafOfModules
