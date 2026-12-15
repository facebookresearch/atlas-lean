/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import MathlibExt.CategoryTheory.Shift.HomologicalCompositionNaturality
import Mathlib.Tactic

/-!
# Coefficient compatibility of the original shifted-single reader

A shift-compatible natural transformation preserves the original
single-object comparison between degree q and degree zero. The native
single-functor shift isomorphism and composed homological shift sequence
give the actual coefficient square, with shift -q and total degree p+q.
No shifted coefficient comparison or spectral-sequence component is an
input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace DerivedCategory.Plus

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {Φ Ψ : Plus C ⥤ Plus D} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
  (α : Φ ⟶ Ψ) [α.CommShift ℤ]

/-- The original shifted-single reader preserves the actual coefficient
transformation through its native shift by -q. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIso_coefficient_app
    (X : C) (p q : ℤ) :
    (homologyFunctor D (p+q)).map (α.app ((singleFunctor C q).obj X)) ≫
        (singleFunctorCompHomologyFunctorShiftIso Ψ p q).hom.app X =
      (singleFunctorCompHomologyFunctorShiftIso Φ p q).hom.app X ≫
        (homologyFunctor D p).map (α.app ((singleFunctor C 0).obj X)) := by
  let B := (singleFunctor C 0).obj X
  let σ := ((singleFunctors C).shiftIso (-q) q 0 (by omega)).inv.app X
  let H := homologyFunctor D (p+q)
  let H₀ := homologyFunctor D 0
  let vΦ := H.map (Φ.map σ)
  let vΨ := H.map (Ψ.map σ)
  let sΦ := H.map ((Φ.commShiftIso (-q)).hom.app B) ≫
    (H₀.shiftIso (-q) (p+q) p (by omega)).hom.app (Φ.obj B)
  let sΨ := H.map ((Ψ.commShiftIso (-q)).hom.app B) ≫
    (H₀.shiftIso (-q) (p+q) p (by omega)).hom.app (Ψ.obj B)
  have hσ : H.map (α.app ((singleFunctor C q).obj X)) ≫ vΨ =
      vΦ ≫ H.map (α.app (B⟦-q⟧)) := by
    simpa only [vΦ, vΨ, ← Functor.map_comp] using congrArg H.map (α.naturality σ).symm
  have hs : H.map (α.app (B⟦-q⟧)) ≫ sΨ =
      sΦ ≫ (homologyFunctor D p).map (α.app B) := by
    simpa only [sΦ, sΨ, Functor.shiftIso, Functor.shift,
      Functor.ShiftSequence.leftComp, Iso.trans_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map,
      Category.id_comp, Category.comp_id] using
      Functor.homologicalComposition_shiftIso_coefficient H₀ α B (-q) (p+q) p (by omega)
  simp only [singleFunctorCompHomologyFunctorShiftIso,
    singleFunctorCompHomologyFunctorShiftIsoOfEq, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map]
  change H.map (α.app ((singleFunctor C q).obj X)) ≫ (vΨ ≫ sΨ) =
    (vΦ ≫ sΦ) ≫ (homologyFunctor D p).map (α.app B)
  calc
    H.map (α.app ((singleFunctor C q).obj X)) ≫ (vΨ ≫ sΨ) =
        (vΦ ≫ H.map (α.app (B⟦-q⟧))) ≫ sΨ := by rw [← Category.assoc, hσ]
    _ = vΦ ≫ (sΦ ≫ (homologyFunctor D p).map (α.app B)) := by rw [Category.assoc, hs]
    _ = (vΦ ≫ sΦ) ≫ (homologyFunctor D p).map (α.app B) := (Category.assoc _ _ _).symm

/-- The original coefficient square also retains an explicit equality
of the total degree with the requested homology degree. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIsoOfEq_coefficient_app
    (X : C) (p q r : ℤ) (hr : p+q = r) :
    (homologyFunctor D r).map (α.app ((singleFunctor C q).obj X)) ≫
        (singleFunctorCompHomologyFunctorShiftIsoOfEq Ψ p q r hr).hom.app X =
      (singleFunctorCompHomologyFunctorShiftIsoOfEq Φ p q r hr).hom.app X ≫
        (homologyFunctor D p).map (α.app ((singleFunctor C 0).obj X)) := by
  subst r
  exact singleFunctorCompHomologyFunctorShiftIso_coefficient_app α X p q

/-- The original shifted-single reader is natural in coefficient
transformations at the functor level. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIso_coefficient (p q : ℤ) :
    Functor.whiskerLeft (singleFunctor C q)
        (Functor.whiskerRight α (homologyFunctor D (p+q))) ≫
        (singleFunctorCompHomologyFunctorShiftIso Ψ p q).hom =
      (singleFunctorCompHomologyFunctorShiftIso Φ p q).hom ≫
        Functor.whiskerLeft (singleFunctor C 0)
          (Functor.whiskerRight α (homologyFunctor D p)) := by
  apply NatTrans.ext
  funext X
  exact singleFunctorCompHomologyFunctorShiftIso_coefficient_app α X p q

/-- The inverse shifted-single reader preserves the same original
coefficient map, with its original integer degrees. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIso_inv_coefficient_app
    (X : C) (p q : ℤ) :
    (singleFunctorCompHomologyFunctorShiftIso Φ p q).inv.app X ≫
        (homologyFunctor D p).map (α.app ((singleFunctor C 0).obj X)) =
      (homologyFunctor D (p+q)).map (α.app ((singleFunctor C q).obj X)) ≫
        (singleFunctorCompHomologyFunctorShiftIso Ψ p q).inv.app X := by
  apply (cancel_mono ((singleFunctorCompHomologyFunctorShiftIso Ψ p q).hom.app X)).1
  simp only [Category.assoc, singleFunctorCompHomologyFunctorShiftIso_coefficient_app,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end DerivedCategory.Plus
