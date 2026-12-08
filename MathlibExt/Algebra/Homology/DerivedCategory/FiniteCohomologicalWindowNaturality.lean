/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindow

/-!
# Finite windows and noninvertible transformations

Both functors may have different amplitudes, provided the selected
interval is valid for both. The actual cospan proves compatibility with
an arbitrary natural transformation, its vertical composition and a
derived input morphism. No invertibility of the transformation is used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T U : DerivedCategory C ⥤ DerivedCategory D)
  [T.CommShift ℤ] [T.IsTriangulated] [U.CommShift ℤ] [U.IsTriangulated]
  (e d e' d' n a b : ℤ) [StructuralAmplitude T e d] [StructuralAmplitude U e' d']
  (ha : a + d ≤ n) (hb : n ≤ b + e) (ha' : a + d' ≤ n) (hb' : n ≤ b + e')
  (α : T ⟶ U) (K : DerivedCategory C)

/-- The actual window comparison respects a noninvertible transformation of T. -/
@[reassoc]
theorem comparisonIso_transformation :
    (homologyFunctor D n).map (α.app K) ≫ (comparisonIso U e' d' n a b ha' hb' K).hom =
      (comparisonIso T e d n a b ha hb K).hom ≫
        (homologyFunctor D n).map (α.app ((window a b).obj K)) := by
  letI := upperMap_isIso U e' d' n a b K hb'
  apply (cancel_mono (upperMap U n a b K)).mp
  rw [Category.assoc, comparisonIso_cospan, lowerMap_transformation,
    Category.assoc, upperMap_transformation, ← Category.assoc, comparisonIso_cospan]

/-- The same square holds as a natural-transformation identity. -/
theorem comparisonNatIso_transformation :
    whiskerRight α (homologyFunctor D n) ≫ (comparisonNatIso U e' d' n a b ha' hb').hom =
      (comparisonNatIso T e d n a b ha hb).hom ≫
        whiskerLeft (window a b) (whiskerRight α (homologyFunctor D n)) := by
  apply NatTrans.ext
  intro K
  exact comparisonIso_transformation T U e d e' d' n a b ha hb ha' hb' α K

variable (V : DerivedCategory C ⥤ DerivedCategory D) [V.CommShift ℤ] [V.IsTriangulated]
  (e'' d'' : ℤ) [StructuralAmplitude V e'' d'']
  (ha'' : a + d'' ≤ n) (hb'' : n ≤ b + e'') (β : U ⟶ V)

/-- The actual squares respect vertical composition without an isomorphism premise. -/
theorem comparisonIso_transformation_comp :
    (homologyFunctor D n).map (α.app K) ≫ (homologyFunctor D n).map (β.app K) ≫
        (comparisonIso V e'' d'' n a b ha'' hb'' K).hom =
      (comparisonIso T e d n a b ha hb K).hom ≫
        (homologyFunctor D n).map (α.app ((window a b).obj K)) ≫
          (homologyFunctor D n).map (β.app ((window a b).obj K)) := by
  rw [comparisonIso_transformation U V e' d' e'' d'' n a b ha' hb' ha'' hb'' β K,
    ← Category.assoc, comparisonIso_transformation T U e d e' d' n a b ha hb ha' hb' α K,
    Category.assoc]

end DerivedCategory.FiniteWindow
