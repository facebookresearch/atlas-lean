/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# The associated sheaf of sectionwise module homology

For a short complex of sheaves of modules, forget the sheaf condition and take native
homology in the category of presheaves of modules. Evaluation preserves finite limits
and finite colimits, so `ShortComplex.mapHomologyIso` identifies its values with the
homology of the evaluated complexes. Its comparison to the underlying presheaf of
sheaf-module homology is locally bijective and induces an isomorphism after sheafification.
The map before sheafification need not be a sectionwise isomorphism.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

local notation "S" => underlyingRingSheaf
local notation "F" => SheafOfModules.forget
local notation "P" => PresheafOfModules.toPresheaf
local notation "Q" => ShortComplex.map

variable (K : ShortComplex (SheafOfModules.{w} (S J R)))

/-- Forgetting the sheaf condition preserves the native cycle kernel, with the original
inclusion into the middle module. -/
def sectionwiseCyclesIso : (Q K (F (S J R))).cycles ≅ K.cycles.val :=
  ((Q K (F (S J R))).isoCyclesOfIsLimit
    (isLimitForkMapOfIsLimit' (F (S J R)) K.iCycles_g K.cyclesIsKernel)).symm

private theorem sectionwiseCyclesIso_i :
    (sectionwiseCyclesIso J R K).hom ≫ K.iCycles.val = (Q K (F (S J R))).iCycles :=
  (Q K (F (S J R))).isoCyclesOfIsLimit_inv_ι
    (isLimitForkMapOfIsLimit' (F (S J R)) K.iCycles_g K.cyclesIsKernel)

private theorem sectionwiseCyclesIso_toCycles :
    (Q K (F (S J R))).toCycles ≫ (sectionwiseCyclesIso J R K).hom = K.toCycles.val := by
  let G := F (S J R)
  apply (cancel_mono (G.map K.iCycles)).1
  change ((Q K G).toCycles ≫ (sectionwiseCyclesIso J R K).hom) ≫ K.iCycles.val =
    K.toCycles.val ≫ K.iCycles.val
  rw [Category.assoc, sectionwiseCyclesIso_i]
  exact ((Q K G).toCycles_i).trans
    ((congrArg G.map K.toCycles_i).symm.trans (G.map_comp K.toCycles K.iCycles))

/-- The canonical map from native presheaf homology to the underlying presheaf of the
native sheaf homology, descended from the cycle comparison. -/
def sectionwiseHomologyComparison : (Q K (F (S J R))).homology ⟶ K.homology.val :=
  (Q K (F (S J R))).descHomology
    ((sectionwiseCyclesIso J R K).hom ≫ K.homologyπ.val) (by
      rw [← Category.assoc, sectionwiseCyclesIso_toCycles]
      exact congrArg SheafOfModules.Hom.val K.toCycles_comp_homologyπ)

/-- On actual cycle representatives, the comparison is the original homology projection
after identifying the presheaf cycles with the native sheaf cycles. -/
@[reassoc]
theorem sectionwiseHomologyComparison_π :
    (Q K (F (S J R))).homologyπ ≫ sectionwiseHomologyComparison J R K =
      (sectionwiseCyclesIso J R K).hom ≫ K.homologyπ.val :=
  (Q K (F (S J R))).π_descHomology _ _

private theorem sectionwiseHomologyComparison_on_sheaf_cycles (U : Cᵒᵖ)
    (t : K.cycles.val.obj U) :
    (sectionwiseHomologyComparison J R K).app U
      ((Q K (F (S J R))).homologyπ.app U ((sectionwiseCyclesIso J R K).inv.app U t)) =
      K.homologyπ.val.app U t := by
  let e := sectionwiseCyclesIso J R K
  have he := congrArg (fun k : K.cycles.val ⟶ K.cycles.val ↦ k.app U t) e.inv_hom_id
  have hp := congrArg (fun k : (Q K (F (S J R))).cycles ⟶ K.homology.val ↦
    k.app U (e.inv.app U t)) (sectionwiseHomologyComparison_π J R K)
  exact hp.trans (congrArg (K.homologyπ.val.app U) he)

/-- The underlying comparison is locally surjective: use the actual local cycles of the
sheaf homology, then take their native presheaf classes. -/
theorem sectionwiseHomologyComparison_isLocallySurjective : Presheaf.IsLocallySurjective J
    ((P (S J R).obj).map (sectionwiseHomologyComparison J R K)) := by
  constructor
  intro U s
  obtain ⟨D, hD, hs⟩ := internalHomologyπ_exists_local_cycles J R K U s
  refine J.superset_covering ?_ hD
  intro V i hi
  obtain ⟨t, ht⟩ := hs i hi
  refine ⟨_, (sectionwiseHomologyComparison_on_sheaf_cycles J R K (op V) t).trans ht⟩

/-- The underlying comparison is locally injective: equal sheaf homology classes give
local boundaries for the differences of representatives in the presheaf homology. -/
theorem sectionwiseHomologyComparison_isLocallyInjective : Presheaf.IsLocallyInjective J
    ((P (S J R).obj).map (sectionwiseHomologyComparison J R K)) := by
  constructor
  intro U x y hxy
  let L := Q K (F (S J R))
  let e := sectionwiseCyclesIso J R K
  let q := L.homologyπ
  let p := sectionwiseHomologyComparison J R K
  have hsurj := PresheafOfModules.surjective_of_epi q U
  obtain ⟨a, ha⟩ := hsurj x
  obtain ⟨b, hb⟩ := hsurj y
  let a' : K.cycles.val.obj U := e.hom.app U a
  let b' : K.cycles.val.obj U := e.hom.app U b
  have hπ (t : L.cycles.obj U) : p.app U (q.app U t) =
      K.homologyπ.val.app U (e.hom.app U t) :=
    congrArg (fun k : L.cycles ⟶ K.homology.val ↦ k.app U t)
      (sectionwiseHomologyComparison_π J R K)
  have hclass : K.homologyπ.val.app U a' = K.homologyπ.val.app U b' :=
    (hπ a).symm.trans ((congrArg (p.app U) ha).trans
      (hxy.trans ((congrArg (p.app U) hb).symm.trans (hπ b))))
  have hz : K.homologyπ.val.app U (a' - b') = 0 :=
    (map_sub (K.homologyπ.val.app U).hom _ _).trans (sub_eq_zero.mpr hclass)
  obtain ⟨D, hD, hd⟩ := (internalHomologyπ_eq_zero_iff_local_boundaries J R K U.unop
    (a' - b')).1 hz
  refine J.superset_covering ?_ hD
  intro V i hi
  obtain ⟨t, ht⟩ := hd i hi
  let aV : L.cycles.obj (op V) := L.cycles.map i.op a
  let bV : L.cycles.obj (op V) := L.cycles.map i.op b
  have ht' : L.toCycles.app (op V) t = aV - bV := by
    have hfac := congrArg (fun k : K.X₁.val ⟶ K.cycles.val ↦ k.app (op V) t)
      (sectionwiseCyclesIso_toCycles J R K)
    have hdiff : e.hom.app (op V) (aV - bV) = K.cycles.val.map i.op (a' - b') :=
      (map_sub (e.hom.app (op V)).hom aV bV).trans
        ((congrArg₂ (· - ·) (PresheafOfModules.naturality_apply e.hom i.op a)
          (PresheafOfModules.naturality_apply e.hom i.op b)).trans
            (map_sub (K.cycles.val.map i.op).hom a' b').symm)
    apply ((PresheafOfModules.evaluation (S J R).obj (op V)).mapIso e).toLinearEquiv.injective
    exact hfac.trans (ht.trans hdiff.symm)
  have hbdy : q.app (op V) (L.toCycles.app (op V) t) = 0 :=
    congrArg (fun k : K.X₁.val ⟶ L.homology ↦ k.app (op V) t) L.toCycles_comp_homologyπ
  have he : q.app (op V) aV = q.app (op V) bV :=
    sub_eq_zero.mp ((map_sub (q.app (op V)).hom _ _).symm.trans
      ((congrArg (q.app (op V)) ht'.symm).trans hbdy))
  change L.homology.map i.op x = L.homology.map i.op y
  exact (congrArg (L.homology.map i.op) ha).symm.trans
    ((PresheafOfModules.naturality_apply q i.op a).symm.trans
      (he.trans ((PresheafOfModules.naturality_apply q i.op b).trans
        (congrArg (L.homology.map i.op) hb))))

/-- Sheafifying the native presheaf homology gives the native sheaf-module homology.
The arrow is the adjoint transpose of the canonical comparison. -/
def sectionwiseHomologySheafificationIso :
    (PresheafOfModules.sheafification (𝟙 (S J R).obj)).obj (Q K (F (S J R))).homology ≅
      K.homology := by
  let p := sectionwiseHomologyComparison J R K
  let L := PresheafOfModules.sheafification (𝟙 (S J R).obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (S J R).obj)
  have hW : J.W ((P (S J R).obj).map p) :=
    (J.W_iff_isLocallyBijective _).2 ⟨sectionwiseHomologyComparison_isLocallyInjective J R K,
      sectionwiseHomologyComparison_isLocallySurjective J R K⟩
  have : IsIso (L.map p) := by
    have hp : (MorphismProperty.isomorphisms _).inverseImage L p :=
      (PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
        (𝟙 (S J R).obj)) ▸ hW
    exact hp
  let : IsIso adj.counit := inferInstanceAs (IsIso
    (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (S J R).obj)).counit)
  exact asIso (L.map p) ≪≫ (asIso adj.counit).app K.homology

/-- On the sheafification unit this isomorphism recovers the canonical homology comparison. -/
theorem sectionwiseHomologySheafificationIso_unit :
    CategoryTheory.toSheafify J ((Q K (F (S J R))).homology.presheaf) ≫
      (P (S J R).obj).map (sectionwiseHomologySheafificationIso J R K).hom.val =
        (P (S J R).obj).map (sectionwiseHomologyComparison J R K) := by
  let α := 𝟙 (S J R).obj
  let adj := PresheafOfModules.sheafificationAdjunction.{w} α
  let H := (Q K (F (S J R))).homology
  let G := F (S J R) ⋙ PresheafOfModules.restrictScalars α
  let p : H ⟶ G.obj K.homology := sectionwiseHomologyComparison J R K
  let e := sectionwiseHomologySheafificationIso J R K
  have he : e.hom = (adj.homEquiv H K.homology).symm p :=
    (adj.homEquiv_counit H K.homology p).symm
  have h : adj.homEquiv H K.homology e.hom = p :=
    (congrArg (adj.homEquiv H K.homology) he).trans ((adj.homEquiv H K.homology).apply_symm_apply p)
  rw [← PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def α e.hom,
    ← PresheafOfModules.sheafificationAdjunction_homEquiv_apply α e.hom]
  exact congrArg ((P (S J R).obj).map) h

end CategoryTheory.ModuleObj
