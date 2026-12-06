/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Internal module cokernels and sheafification

For a fixed sheaf of scalars, the internal cokernel is the associated sheaf of the
presheaf-module quotient. Its projection first takes the quotient class in the presheaf
and then applies the sheafification unit; this does not assert a sectionwise cokernel
in the sheaf category.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf
local notation "L" => PresheafOfModules.sheafification

/-- The native sheafification adjunction with the identity scalar map. -/
abbrev fixedModuleSheafificationAdj (T : Sheaf J RingCat.{w}) :
    PresheafOfModules.sheafification.{w} (𝟙 T.obj) ⊣
      SheafOfModules.forget T ⋙ PresheafOfModules.restrictScalars (𝟙 T.obj) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 T.obj)

variable {M N P : SheafOfModules.{w} (S J R)} (f : M ⟶ N)

/-- The associated sheaf of the native presheaf-module cokernel, viewed as an internal module. -/
abbrev internalSheafifiedCokernel (f : M ⟶ N) :=
  (E J R).inverse.obj ((L (𝟙 (S J R).obj)).obj (cokernel f.val))

private def sheafifiedCokernelIso :
    (L (𝟙 (S J R).obj)).obj (cokernel f.val) ≅ cokernel f := by
  let adj := fixedModuleSheafificationAdj J (S J R)
  letI : IsIso adj.counit := inferInstanceAs
    (IsIso (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (S J R).obj)).counit)
  exact PreservesCokernel.iso (L (𝟙 (S J R).obj)) f.val ≪≫
    cokernel.mapIso _ f ((asIso adj.counit).app M) ((asIso adj.counit).app N)
      (adj.counit.naturality f)

private theorem sheafifiedCokernelIso_π :
    (L (𝟙 (S J R).obj)).map (cokernel.π f.val) ≫ (sheafifiedCokernelIso J R f).hom =
      (fixedModuleSheafificationAdj J (S J R)).counit.app N ≫ cokernel.π f := by
  simp only [sheafifiedCokernelIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc]
  exact cokernel.π_desc ((L (𝟙 (S J R).obj)).map f.val)
    ((fixedModuleSheafificationAdj J (S J R)).counit.app N ≫ cokernel.π f) _

/-- The native sheaf-module cokernel corresponds to the sheafified presheaf quotient under
 the actual fixed-ring equivalence. -/
@[no_expose]
def internalSheafifiedCokernelIso :
    (E J R).inverse.obj (cokernel f) ≅ internalSheafifiedCokernel J R f :=
  (E J R).inverse.mapIso (sheafifiedCokernelIso J R f).symm

/-- The internal projection to the sheafified quotient uses the inverse sheafification counit
on the already-sheaf target before mapping the native presheaf quotient. -/
def internalSheafifiedCokernelπ : (E J R).inverse.obj N ⟶ internalSheafifiedCokernel J R f :=
  (E J R).inverse.map
    (inv ((fixedModuleSheafificationAdj J (S J R)).counit.app N) ≫
      (L (𝟙 (S J R).obj)).map (cokernel.π f.val))

/-- The comparison carries the actual internal image of the native cokernel projection to
 the quotient projection into the associated sheaf. -/
@[reassoc]
theorem internalSheafifiedCokernelIso_π :
    (E J R).inverse.map (cokernel.π f) ≫ (internalSheafifiedCokernelIso J R f).hom =
      internalSheafifiedCokernelπ J R f := by
  unfold internalSheafifiedCokernelIso internalSheafifiedCokernelπ
  rw [Functor.mapIso_hom, ← Functor.map_comp]
  congr 1
  apply (cancel_mono (sheafifiedCokernelIso J R f).hom).1
  rw [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  let c := (fixedModuleSheafificationAdj J (S J R)).counit.app N
  let e := (L (𝟙 (S J R).obj)).obj N.val
  calc
    cokernel.π f = inv c ≫ c ≫ cokernel.π f := (IsIso.inv_hom_id_assoc c _).symm
    _ = _ := congrArg (fun k : e ⟶ cokernel f ↦ inv c ≫ k)
      (sheafifiedCokernelIso_π J R f).symm

/-- At any stage the projection sends a section to its presheaf quotient class followed by the
 actual associated-sheaf unit. -/
theorem internalSheafifiedCokernelπ_apply (U : Cᵒᵖ) (s : N.val.obj U) :
    (internalSheafifiedCokernelπ J R f).hom.hom.app U s =
      (CategoryTheory.toSheafify J (cokernel f.val).presheaf).app U
        ((cokernel.π f.val).app U s) := by
  let adj := fixedModuleSheafificationAdj J (S J R)
  let G := SheafOfModules.forget (S J R) ⋙ PresheafOfModules.restrictScalars (𝟙 (S J R).obj)
  let p := cokernel.π f.val
  have hη : adj.unit.app (G.obj N) = G.map (inv (adj.counit.app N)) := by
    apply (cancel_mono (G.map (adj.counit.app N))).1
    rw [← G.map_comp, IsIso.inv_hom_id, G.map_id]
    exact adj.right_triangle_components N
  have h : p ≫ adj.unit.app (cokernel f.val) =
      G.map (inv (adj.counit.app N) ≫ (L (𝟙 (S J R).obj)).map p) := by
    rw [G.map_comp, ← hη]
    exact adj.unit.naturality p
  have he := congrArg ((PresheafOfModules.toPresheaf (S J R).obj).map) h
  simp only [Functor.map_comp] at he
  let Q := (L (𝟙 (S J R).obj)).obj (cokernel f.val)
  exact (congrArg (fun k : N.val.presheaf ⟶ Q.val.presheaf ↦ (k.app U) s) he).symm

section LinearQuotient

attribute [local instance] ModuleCat.hasCokernels_moduleCat

/-- Evaluating the presheaf quotient at `U` identifies it linearly with the quotient by the
range of the map on sections. This equivalence is before sheafification. -/
def presheafCokernelSectionEquiv (U : Cᵒᵖ) :
    (cokernel f.val).obj U ≃ₗ[(S J R).obj.obj U]
      (N.val.obj U ⧸ (f.val.app U).hom.range) :=
  let ev := PresheafOfModules.evaluation (S J R).obj U
  (PreservesCokernel.iso ev f.val ≪≫
    ModuleCat.cokernelIsoRangeQuotient (ev.map f.val)).toLinearEquiv

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The native presheaf cokernel projection takes the literal quotient class at each stage. -/
theorem presheafCokernelSectionEquiv_π (U : Cᵒᵖ) (s : N.val.obj U) :
    presheafCokernelSectionEquiv J R f U ((cokernel.π f.val).app U s) =
      (f.val.app U).hom.range.mkQ s := by
  let ev := PresheafOfModules.evaluation (S J R).obj U
  let q := ModuleCat.cokernelIsoRangeQuotient (ev.map f.val)
  let e := PreservesCokernel.iso ev f.val ≪≫ q
  have h : ev.map (cokernel.π f.val) ≫ e.hom =
      ModuleCat.ofHom (ev.map f.val).hom.range.mkQ := by
    simp only [e, q, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
      ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  exact congrArg (fun k : ev.obj N.val ⟶ _ ↦ k s) h

/-- The internal cokernel projection is the associated-sheaf unit applied to the linear
quotient class, expressed in the native presheaf cokernel coordinates. -/
theorem internalSheafifiedCokernelπ_class (U : Cᵒᵖ) (s : N.val.obj U) :
    (internalSheafifiedCokernelπ J R f).hom.hom.app U s =
      (CategoryTheory.toSheafify J (cokernel f.val).presheaf).app U
        ((presheafCokernelSectionEquiv J R f U).symm ((f.val.app U).hom.range.mkQ s)) := by
  have h := presheafCokernelSectionEquiv_π J R f U s
  have hq : (cokernel.π f.val).app U s =
      (presheafCokernelSectionEquiv J R f U).symm ((f.val.app U).hom.range.mkQ s) := by
    apply (presheafCokernelSectionEquiv J R f U).injective
    exact h.trans ((presheafCokernelSectionEquiv J R f U).apply_symm_apply _).symm
  exact (internalSheafifiedCokernelπ_apply J R f U s).trans
    (congrArg (fun t : (cokernel f.val).obj U ↦
      (CategoryTheory.toSheafify J (cokernel f.val).presheaf).app U t) hq)

end LinearQuotient

/-- The internal map is killed by the projection to the associated sheaf of the quotient. -/
theorem internalSheafifiedCokernel_condition :
    (E J R).inverse.map f ≫ internalSheafifiedCokernelπ J R f = 0 := by
  rw [← internalSheafifiedCokernelIso_π, ← Category.assoc, ← Functor.map_comp,
    cokernel.condition, Functor.map_zero, zero_comp]

/-- The quotient into the associated sheaf is a colimiting cofork of the actual internal map. -/
@[no_expose]
def internalSheafifiedCokernelIsColimit : IsColimit
    (CokernelCofork.ofπ (internalSheafifiedCokernelπ J R f)
      (internalSheafifiedCokernel_condition J R f)) :=
  IsColimit.ofIsoColimit (isColimitOfHasCokernelOfPreservesColimit (E J R).inverse f)
    (Cofork.ext (internalSheafifiedCokernelIso J R f) (internalSheafifiedCokernelIso_π J R f))

/-- The descent out of the associated sheaf, induced by the native module cokernel descent. -/
def internalSheafifiedCokernelDesc (g : N ⟶ P) (hg : f ≫ g = 0) :
    internalSheafifiedCokernel J R f ⟶ (E J R).inverse.obj P :=
  (internalSheafifiedCokernelIso J R f).inv ≫ (E J R).inverse.map (cokernel.desc f g hg)

/-- The descent has the given composite with the associated-sheaf quotient projection. -/
@[reassoc (attr := simp)]
theorem internalSheafifiedCokernelπ_desc (g : N ⟶ P) (hg : f ≫ g = 0) :
    internalSheafifiedCokernelπ J R f ≫ internalSheafifiedCokernelDesc J R f g hg =
      (E J R).inverse.map g := by
  rw [internalSheafifiedCokernelDesc, ← internalSheafifiedCokernelIso_π,
    Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, cokernel.π_desc]

/-- The projection determines the descended map uniquely in the internal module category. -/
theorem internalSheafifiedCokernelDesc_unique (g : N ⟶ P) (hg : f ≫ g = 0)
    (k : internalSheafifiedCokernel J R f ⟶ (E J R).inverse.obj P)
    (hk : internalSheafifiedCokernelπ J R f ≫ k = (E J R).inverse.map g) :
    k = internalSheafifiedCokernelDesc J R f g hg :=
  Cofork.IsColimit.hom_ext (internalSheafifiedCokernelIsColimit J R f)
    (hk.trans (internalSheafifiedCokernelπ_desc J R f g hg).symm)

end CategoryTheory.ModuleObj
