/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedUniversal
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Native categorical cokernels of mixed coefficient images

The actual source Ext map followed by its coefficient component has the
existing mixed image as its range. Native universe lifts put its two Ext
groups in one additive category without identifying their original worlds.
The existing mixed universal reader proves that the lifted mixed quotient
is the categorical cokernel of that actual map.

The comparison is constructed from the two cokernel universal properties.
It is not a supplied model isomorphism and introduces no new quotient
engine. Its projection equation is used to normalize the native snake
connecting map at the mixed quotient.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G) (X Y : C) (n : ℕ)

/-- The actual coefficient source map, in a common native value universe. -/
def mixedLiftedArrow : Arrow AddCommGrpCat.{max eC eD} :=
  Arrow.mk (AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n)).comp
        (F.mapExtAddHom X Y n : Ext.{eC} X Y n →+
          Ext.{eD} (F.obj X) (F.obj Y) n)).comp
        AddEquiv.ulift.toAddMonoidHom) :
      ULift.{max eC eD} (Ext.{eC} X Y n) →+
        ULift.{max eC eD} (Ext.{eD} (F.obj X) (G.obj Y) n)))

private def mixedLiftedProjection : (mixedLiftedArrow α X Y n).right ⟶
    AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X Y n)) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((QuotientAddGroup.mk' (mixedImage α X Y n)).comp
      AddEquiv.ulift.toAddMonoidHom))

private theorem mixedLiftedProjection_zero :
    (mixedLiftedArrow α X Y n).hom ≫ mixedLiftedProjection α X Y n = 0 := by
  apply AddCommGrpCat.ext
  intro z
  apply ULift.ext
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z.down, rfl⟩

/-- The canonical mixed quotient cofork of the actual lifted source map. -/
def mixedLiftedCofork : CokernelCofork (mixedLiftedArrow α X Y n).hom :=
  CokernelCofork.ofπ (mixedLiftedProjection α X Y n)
    (mixedLiftedProjection_zero α X Y n)

/-- The existing mixed universal reader earns the categorical cokernel property of this cofork. -/
def mixedLiftedCoforkIsColimit : IsColimit (mixedLiftedCofork α X Y n) := by
  refine CokernelCofork.IsColimit.ofπ _ _ ?_ ?_ ?_
  · intro W f hf
    let raw : Ext.{eD} (F.obj X) (G.obj Y) n →+ W :=
      f.hom.comp AddEquiv.ulift.symm.toAddMonoidHom
    have hraw (a : Ext.{eC} X Y n) :
        raw ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0 :=
      ConcreteCategory.congr_hom hf (ULift.up a)
    exact AddCommGrpCat.ofHom
      ((mixedDesc α X Y n raw hraw).comp AddEquiv.ulift.toAddMonoidHom)
  · intro W f hf
    apply AddCommGrpCat.ext
    intro z
    rfl
  · intro W f hf g hg
    apply AddCommGrpCat.ext
    intro q
    rcases q with ⟨q⟩
    refine QuotientAddGroup.induction_on q (fun z => ?_)
    exact ConcreteCategory.congr_hom hg (ULift.up z)

private theorem mixedLiftedProjection_epi : Epi (mixedLiftedProjection α X Y n) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr (by
    intro q
    rcases q with ⟨q⟩
    refine QuotientAddGroup.induction_on q (fun z => ?_)
    exact ⟨ULift.up z, rfl⟩)

/-- The native cokernel and the lifted mixed quotient are canonically isomorphic by their actual universal properties. -/
def mixedLiftedCokernelIso : cokernel (mixedLiftedArrow α X Y n).hom ≅
    AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X Y n)) where
  hom := cokernel.desc (mixedLiftedArrow α X Y n).hom
    (mixedLiftedProjection α X Y n) (mixedLiftedProjection_zero α X Y n)
  inv := (mixedLiftedCoforkIsColimit α X Y n).desc
    (CokernelCofork.ofπ (cokernel.π (mixedLiftedArrow α X Y n).hom)
      (cokernel.condition _))
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (mixedLiftedArrow α X Y n).hom)).1
    simp only [Category.assoc, cokernel.π_desc, Category.comp_id]
    exact (mixedLiftedCoforkIsColimit α X Y n).fac _ _
  inv_hom_id := by
    haveI := mixedLiftedProjection_epi α X Y n
    apply (cancel_epi (mixedLiftedProjection α X Y n)).1
    rw [← Category.assoc, (mixedLiftedCoforkIsColimit α X Y n).fac,
      cokernel.π_desc, Category.comp_id]

/-- The canonical isomorphism identifies the native cokernel projection with the actual quotient projection. -/
@[reassoc]
theorem mixedLiftedCokernelIso_projection :
    cokernel.π (mixedLiftedArrow α X Y n).hom ≫ (mixedLiftedCokernelIso α X Y n).hom =
      (mixedLiftedCofork α X Y n).π :=
  cokernel.π_desc _ _ _

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
