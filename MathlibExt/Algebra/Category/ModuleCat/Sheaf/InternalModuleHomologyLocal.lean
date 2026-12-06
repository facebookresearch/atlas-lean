/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalCokernelLocalZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Local representatives for internal sheaf-module homology

The native quotient from cycles to homology, viewed under the fixed-ring equivalence, has
local cycle representatives on a covering sieve. A cycle class vanishes precisely when it
is locally represented by boundaries. No quotient formula for the homology of sections is
asserted.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf

private theorem projection_app_surjective {M N : SheafOfModules.{w} (S J R)} (f : M ⟶ N)
    (U : Cᵒᵖ) : Function.Surjective ((cokernel.π f.val).app U) := by
  let e := presheafCokernelSectionEquiv J R f U
  let : Module ((S J R).obj.obj U) (N.val.obj U) := (N.val.obj U).isModule
  intro a
  obtain ⟨s, hs⟩ := ((f.val.app U).hom.range.mkQ_surjective) (e a)
  exact ⟨s, e.injective ((presheafCokernelSectionEquiv_π J R f U s).trans hs)⟩

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

private theorem internalProjection_isLocallySurjective
    {M N : SheafOfModules.{w} (S J R)} (f : M ⟶ N) :
    Presheaf.IsLocallySurjective J (internalSheafifiedCokernelπ J R f).hom.hom := by
  let Q := cokernel f.val
  let p := (PresheafOfModules.toPresheaf (S J R).obj).map (cokernel.π f.val)
  let η := CategoryTheory.toSheafify J Q.presheaf
  have h : Functor.whiskerRight (p ≫ η) (forget AddCommGrpCat.{w}) =
      (internalSheafifiedCokernelπ J R f).hom.hom := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    exact (internalSheafifiedCokernelπ_apply J R f U s).symm
  have hη : Presheaf.IsLocallySurjective J η := (J.W_toSheafify Q.presheaf).isLocallySurjective
  rw [← h]
  apply (Presheaf.isLocallySurjective_iff_whisker_forget J (p ≫ η)).1
  constructor
  intro U s
  refine J.superset_covering ?_ (hη.imageSieve_mem s)
  intro V i hi
  obtain ⟨a, ha⟩ := hi
  obtain ⟨t, ht⟩ := projection_app_surjective J R f (op V) a
  refine ⟨t, ?_⟩
  change η.app (op V) (p.app (op V) t) = _
  exact (congrArg (fun x : Q.obj (op V) ↦ η.app (op V) x) ht).trans ha

variable (K : ShortComplex (SheafOfModules.{w} (S J R)))

private def quotientHomologyIso : cokernel K.toCycles ≅ K.homology :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel K.toCycles) K.homologyIsCokernel

private theorem quotientHomologyIso_π :
    cokernel.π K.toCycles ≫ (quotientHomologyIso J R K).hom = K.homologyπ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel K.toCycles)
    K.homologyIsCokernel WalkingParallelPair.one

private def associatedHomologyIso :
    internalSheafifiedCokernel J R K.toCycles ≅ (E J R).inverse.obj K.homology :=
  (internalSheafifiedCokernelIso J R K.toCycles).symm ≪≫
    (E J R).inverse.mapIso (quotientHomologyIso J R K)

private theorem associatedHomologyIso_π :
    internalSheafifiedCokernelπ J R K.toCycles ≫ (associatedHomologyIso J R K).hom =
      (E J R).inverse.map K.homologyπ := by
  unfold associatedHomologyIso
  rw [← internalSheafifiedCokernelIso_π, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.mapIso_hom, ← Functor.map_comp, quotientHomologyIso_π]

/-- Every homology section has local cycle representatives under the actual native homology
projection viewed as an internal module map. -/
theorem internalHomologyπ_exists_local_cycles (U : C) (s : K.homology.val.obj (op U)) :
    ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), T i →
      ∃ t : K.cycles.val.obj (op V),
        ((E J R).inverse.map K.homologyπ).hom.hom.app (op V) t =
          K.homology.val.map i.op s := by
  let p := internalSheafifiedCokernelπ J R K.toCycles
  let q := (associatedHomologyIso J R K).hom
  let F := (E J R).inverse
  have hq (V : Cᵒᵖ) : Function.Surjective (q.hom.hom.app V) := by
    intro y
    exact ⟨(associatedHomologyIso J R K).inv.hom.hom.app V y,
      congrArg (fun m : F.obj K.homology ⟶ F.obj K.homology ↦ m.hom.hom.app V y)
        (associatedHomologyIso J R K).inv_hom_id⟩
  let : Presheaf.IsLocallySurjective J q.hom.hom :=
    Presheaf.isLocallySurjective_of_surjective J q.hom.hom hq
  let : Presheaf.IsLocallySurjective J p.hom.hom :=
    internalProjection_isLocallySurjective J R K.toCycles
  have hcomp : p.hom.hom ≫ q.hom.hom = (F.map K.homologyπ).hom.hom :=
    congrArg (fun m : F.obj K.cycles ⟶ F.obj K.homology ↦ m.hom.hom)
      (associatedHomologyIso_π J R K)
  let : Presheaf.IsLocallySurjective J (F.map K.homologyπ).hom.hom := by
    rw [← hcomp]
    infer_instance
  let s' : (F.obj K.homology).X.obj.obj (op U) := s
  let r := (F.map K.homologyπ).hom.hom
  refine ⟨Presheaf.imageSieve r (U := U) s', Presheaf.imageSieve_mem J r (U := op U) s', ?_⟩
  intro V i hi
  exact hi

/-- A cycle maps to zero under the internal homology projection exactly when its restrictions
are actual boundaries on a covering sieve. -/
theorem internalHomologyπ_eq_zero_iff_local_boundaries (U : C) (s : K.cycles.val.obj (op U)) :
    ((E J R).inverse.map K.homologyπ).hom.hom.app (op U) s =
      (0 : K.homology.val.obj (op U)) ↔
    ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), T i →
      ∃ t : K.X₁.val.obj (op V),
        K.toCycles.val.app (op V) t = K.cycles.val.map i.op s := by
  let F := (E J R).inverse
  let p := internalSheafifiedCokernelπ J R K.toCycles
  let e := associatedHomologyIso J R K
  let A := (PresheafOfModules.sheafification (𝟙 (S J R).obj)).obj (cokernel K.toCycles.val)
  let q : A ⟶ K.homology := F.preimage e.hom
  have hq : F.map q = e.hom := F.map_preimage e.hom
  have hzero : e.hom.hom.hom.app (op U) (0 : A.val.obj (op U)) =
      (0 : K.homology.val.obj (op U)) := by
    exact (congrArg (fun m : F.obj A ⟶ F.obj K.homology ↦
      m.hom.hom.app (op U) (0 : A.val.obj (op U))) hq).symm.trans
        (map_zero (q.val.app (op U)).hom)
  have hclass := congrArg (fun m : F.obj K.cycles ⟶ F.obj K.homology ↦
    m.hom.hom.app (op U) s) (associatedHomologyIso_π J R K)
  change e.hom.hom.hom.app (op U) (p.hom.hom.app (op U) s) = _ at hclass
  have hinj : Function.Injective (e.hom.hom.hom.app (op U)) := by
    intro x y h
    have hinv (z : A.val.obj (op U)) :
        e.inv.hom.hom.app (op U) (e.hom.hom.hom.app (op U) z) = z :=
      congrArg (fun m : F.obj A ⟶ F.obj A ↦ m.hom.hom.app (op U) z) e.hom_inv_id
    exact (hinv x).symm.trans ((congrArg (e.inv.hom.hom.app (op U)) h).trans (hinv y))
  have hh : ((F.map K.homologyπ).hom.hom.app (op U)) s =
      (0 : K.homology.val.obj (op U)) ↔
      p.hom.hom.app (op U) s = (0 : A.val.obj (op U)) := by
    constructor
    · intro h
      exact hinj (hclass.trans (h.trans hzero.symm))
    · intro h
      exact hclass.symm.trans ((congrArg (e.hom.hom.hom.app (op U)) h).trans hzero)
  exact hh.trans (internalSheafifiedCokernelπ_eq_zero_iff_exists_cover J R K.toCycles U s)

end CategoryTheory.ModuleObj
