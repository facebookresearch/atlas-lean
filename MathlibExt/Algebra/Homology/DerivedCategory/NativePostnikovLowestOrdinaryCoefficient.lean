/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovLowestEdge
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFilteredCoefficient
import Mathlib.Tactic

/-!
# Native ordinary coefficients on the original lowest Postnikov edge

The original lower-supported input gives the existing lowest edge
Hᵃ(R⁺F(A)) ≅ R⁰F(Hᵃ(A)). Its actual finite-truncation, adjacent-interval,
single-shift and singleton maps commute with the original derived
coefficient transformation. The target coefficient is the native
ordinary R⁰α map on the original homology object.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The existing original lowest edge sends the actual bounded-below
coefficient map to the native ordinary degree-zero map. -/
@[reassoc]
theorem nativeRightDerivedPostnikovLowestEdgeIso_ordinary_coefficient
    (A : DerivedCategory.Plus C) (a : ℤ) [A.IsGE a] :
    (DerivedCategory.Plus.homologyFunctor D a).map (α.rightDerivedFunctorPlus.app A) ≫
        (nativeRightDerivedPostnikovLowestEdgeIso G A a).hom =
      (nativeRightDerivedPostnikovLowestEdgeIso F A a).hom ≫
        (NatTrans.rightDerived α 0).app ((DerivedCategory.Plus.homologyFunctor C a).obj A) := by
  let B := ((DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1)).obj A
  let V := nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C)) A a (a+1)
  let Y := (DerivedCategory.Plus.homologyFunctor C a).obj A
  let H := DerivedCategory.Plus.homologyFunctor D a
  let H₀ := DerivedCategory.Plus.homologyFunctor D 0
  let cA := H.map (α.rightDerivedFunctorPlus.app A)
  let cB := H.map (α.rightDerivedFunctorPlus.app B)
  let cV := H.map (α.rightDerivedFunctorPlus.app V)
  let cq := H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C a).obj Y))
  let c₀ := H₀.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj Y))
  let tF := (nativeRightDerivedPostnikovTruncLTIso F A (a+1) a (by omega)).inv
  let tG := (nativeRightDerivedPostnikovTruncLTIso G A (a+1) a (by omega)).inv
  let u := (nativeRightDerivedPostnikovLowestIntervalIso A a).hom
  let v := (nativeRightDerivedPostnikovIntervalSingleIso A a).hom
  let uF := H.map (F.rightDerivedFunctorPlus.map u)
  let uG := H.map (G.rightDerivedFunctorPlus.map u)
  let vF := H.map (F.rightDerivedFunctorPlus.map v)
  let vG := H.map (G.rightDerivedFunctorPlus.map v)
  let sF := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
    F.rightDerivedFunctorPlus 0 a a (by omega)).hom.app Y
  let sG := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
    G.rightDerivedFunctorPlus 0 a a (by omega)).hom.app Y
  let rF := (F.rightDerivedFunctorPlusSingleIso 0).hom.app Y
  let rG := (G.rightDerivedFunctorPlusSingleIso 0).hom.app Y
  let μ := (NatTrans.rightDerived α 0).app Y
  have ht : cA ≫ tG = tF ≫ cB := by
    apply (cancel_mono (nativeRightDerivedPostnikovTruncLTIso G A (a+1) a (by omega)).hom).1
    simp only [cA, tG, tF, cB, Category.assoc,
      nativeRightDerivedPostnikovTruncLTIso_coefficient,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have hu : cB ≫ uG = uF ≫ cV := by
    simpa only [cB, uG, uF, cV, ← Functor.map_comp] using
      congrArg H.map (α.rightDerivedFunctorPlus.naturality u).symm
  have hv : cV ≫ vG = vF ≫ cq := by
    simpa only [cV, vG, vF, cq, ← Functor.map_comp] using
      congrArg H.map (α.rightDerivedFunctorPlus.naturality v).symm
  have hs : cq ≫ sG = sF ≫ c₀ :=
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq_coefficient_app
      α.rightDerivedFunctorPlus Y 0 a a (by omega)
  have hr : c₀ ≫ rG = rF ≫ μ := rightDerivedFunctorPlusSingleIso_coefficient_app α Y 0
  rw [nativeRightDerivedPostnikovLowestEdgeIso_hom, nativeRightDerivedPostnikovLowestEdgeIso_hom]
  change cA ≫ (tG ≫ uG ≫ vG ≫ sG ≫ rG) = (tF ≫ uF ≫ vF ≫ sF ≫ rF) ≫ μ
  calc
    cA ≫ (tG ≫ uG ≫ vG ≫ sG ≫ rG) =
        (tF ≫ cB) ≫ (uG ≫ vG ≫ sG ≫ rG) := by rw [← Category.assoc, ht]
    _ = tF ≫ (uF ≫ cV) ≫ vG ≫ sG ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun z => tF ≫ z ≫ vG ≫ sG ≫ rG) hu
    _ = tF ≫ uF ≫ (vF ≫ cq) ≫ sG ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun z => tF ≫ uF ≫ z ≫ sG ≫ rG) hv
    _ = tF ≫ uF ≫ vF ≫ (sF ≫ c₀) ≫ rG := by
      simpa only [Category.assoc] using congrArg (fun z => tF ≫ uF ≫ vF ≫ z ≫ rG) hs
    _ = tF ≫ uF ≫ vF ≫ sF ≫ (rF ≫ μ) := by
      simpa only [Category.assoc] using congrArg (fun z => tF ≫ uF ≫ vF ≫ sF ≫ z) hr
    _ = (tF ≫ uF ≫ vF ≫ sF ≫ rF) ≫ μ := by simp only [Category.assoc]

/-- The inverse original lowest edge retains that same actual native
ordinary degree-zero coefficient map. -/
@[reassoc]
theorem nativeRightDerivedPostnikovLowestEdgeIso_inv_ordinary_coefficient
    (A : DerivedCategory.Plus C) (a : ℤ) [A.IsGE a] :
    (nativeRightDerivedPostnikovLowestEdgeIso F A a).inv ≫
        (NatTrans.rightDerived α 0).app ((DerivedCategory.Plus.homologyFunctor C a).obj A) =
      (DerivedCategory.Plus.homologyFunctor D a).map (α.rightDerivedFunctorPlus.app A) ≫
        (nativeRightDerivedPostnikovLowestEdgeIso G A a).inv := by
  apply (cancel_mono (nativeRightDerivedPostnikovLowestEdgeIso G A a).hom).1
  simp only [Category.assoc, nativeRightDerivedPostnikovLowestEdgeIso_ordinary_coefficient,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
