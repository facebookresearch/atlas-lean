/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedResolutionCoefficient
import Mathlib.Tactic

/-!
# Bounded-below derived coefficients on the original injective resolution

The native derived unit is invertible on the original extended injective
resolution. Its coefficient square therefore gives the inverse-unit
coefficient square. The original single-to-resolution comparison and
derived/homotopy homology comparison identify the actual bounded-below
derived coefficient map with the original resolution homology map.

Together with the ordinary resolution comparison this uses one original
resolution on both sides; no desired singleton coefficient agreement is
an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComplexShape

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The native bounded-below derived coefficient transformation on the
original single-object input, followed by original degree-n homology. -/
def singleDerivedHomologyCoefficient (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n ⟶
      DerivedCategory.Plus.singleFunctor C 0 ⋙ G.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n :=
  Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
    (Functor.whiskerRight α.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D n))

/-- The original bounded-below derived resolution comparison sends the
actual derived coefficient map to the original resolution homology coefficient. -/
@[reassoc]
theorem rightDerivedPlusIsoRes_coefficient_app (X : C) (n : ℤ) :
    (singleDerivedHomologyCoefficient α n).app X ≫
        (rightDerivedPlusIsoRes G n).hom.app X =
      (rightDerivedPlusIsoRes F n).hom.app X ≫
        (resolutionHomologyCoefficient α n).app X := by
  let P := (resPlus (C := C)).obj X
  let A := α.mapHomotopyCategoryPlus.app P
  let eX := (singleIsoResPlusQh (C := C)).app X
  let H := DerivedCategory.Plus.homologyFunctor D n
  let Hh := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n
  let κ₀ := H.map (α.rightDerivedFunctorPlus.app
    ((DerivedCategory.Plus.singleFunctor C 0).obj X))
  let κ := H.map (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj P))
  let dF := H.map (F.rightDerivedFunctorPlus.map eX.hom)
  let dG := H.map (G.rightDerivedFunctorPlus.map eX.hom)
  let uF := H.map ((resDerivedIso F).inv.app X)
  let uG := H.map ((resDerivedIso G).inv.app X)
  let v := H.map (DerivedCategory.Plus.Qh.map A)
  let zF := (plusHomologyIso (D := D) n).hom.app (F.mapHomotopyCategoryPlus.obj P)
  let zG := (plusHomologyIso (D := D) n).hom.app (G.mapHomotopyCategoryPlus.obj P)
  let μ := Hh.map ((HomotopyCategory.Plus.ι D).map A)
  have h₀ : κ₀ ≫ dG = dF ≫ κ := by
    simpa only [κ₀, dG, dF, κ, ← Functor.map_comp] using
      congrArg H.map (α.rightDerivedFunctorPlus.naturality eX.hom).symm
  have hU :
      α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj P) ≫
          (resDerivedIso G).inv.app X =
        (resDerivedIso F).inv.app X ≫ DerivedCategory.Plus.Qh.map A := by
    apply (cancel_epi ((resDerivedIso F).hom.app X)).1
    have hu : (resDerivedIso F).hom.app X ≫
        α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj P) =
      DerivedCategory.Plus.Qh.map A ≫ (resDerivedIso G).hom.app X :=
      α.rightDerivedFunctorPlus_fach_app P
    calc
      (resDerivedIso F).hom.app X ≫
          (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj P) ≫
            (resDerivedIso G).inv.app X) =
        ((resDerivedIso F).hom.app X ≫
          α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj P)) ≫
            (resDerivedIso G).inv.app X := (Category.assoc _ _ _).symm
      _ = (DerivedCategory.Plus.Qh.map A ≫ (resDerivedIso G).hom.app X) ≫
          (resDerivedIso G).inv.app X := by rw [hu]
      _ = DerivedCategory.Plus.Qh.map A := by
        simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      _ = (resDerivedIso F).hom.app X ≫
          ((resDerivedIso F).inv.app X ≫ DerivedCategory.Plus.Qh.map A) := by
        simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have h₁ : κ ≫ uG = uF ≫ v := by
    simpa only [κ, uG, uF, v, Functor.map_comp] using congrArg H.map hU
  have h₂ : v ≫ zG = zF ≫ μ :=
    (plusHomologyIso (D := D) n).hom.naturality A
  simp only [rightDerivedPlusIsoRes, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, mapPlusCompιIso, resPlusCompιIso,
    Iso.refl_hom, NatTrans.id_app, Functor.comp_map, Functor.map_id,
    Category.comp_id]
  change κ₀ ≫ (dG ≫ uG ≫ zG) = (dF ≫ uF ≫ zF) ≫ μ
  calc
    κ₀ ≫ (dG ≫ uG ≫ zG) = (dF ≫ κ) ≫ (uG ≫ zG) := by
      rw [← Category.assoc, h₀]
    _ = dF ≫ (uF ≫ v) ≫ zG := by
      simpa only [Category.assoc] using congrArg (fun t => dF ≫ t ≫ zG) h₁
    _ = dF ≫ uF ≫ zF ≫ μ := by
      simpa only [Category.assoc] using congrArg (fun t => dF ≫ uF ≫ t) h₂
    _ = (dF ≫ uF ≫ zF) ≫ μ := by simp only [Category.assoc]

/-- The original bounded-below derived resolution comparison is natural
in the actual coefficient transformations at the functor level. -/
@[reassoc]
theorem rightDerivedPlusIsoRes_coefficient (n : ℤ) :
    singleDerivedHomologyCoefficient α n ≫ (rightDerivedPlusIsoRes G n).hom =
      (rightDerivedPlusIsoRes F n).hom ≫ resolutionHomologyCoefficient α n := by
  apply NatTrans.ext
  funext X
  exact rightDerivedPlusIsoRes_coefficient_app α X n

/-- The inverse original bounded-below resolution comparison preserves
the actual derived coefficient transformation. -/
@[reassoc]
theorem rightDerivedPlusIsoRes_inv_coefficient_app (X : C) (n : ℤ) :
    (rightDerivedPlusIsoRes F n).inv.app X ≫ (singleDerivedHomologyCoefficient α n).app X =
      (resolutionHomologyCoefficient α n).app X ≫
        (rightDerivedPlusIsoRes G n).inv.app X := by
  apply (cancel_mono ((rightDerivedPlusIsoRes G n).hom.app X)).1
  simp only [Category.assoc, rightDerivedPlusIsoRes_coefficient_app,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle
