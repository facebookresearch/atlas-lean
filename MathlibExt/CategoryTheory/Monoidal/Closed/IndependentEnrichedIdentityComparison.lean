/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentProductComparison

/-!
# The canonical closed comparison preserves the original enriched identity

The two actual adjunctions and the canonical unit/product comparison
preserve Mathlib's closed enriched identity. Carrier and Hom universes
are independent; no identity preservation outcome is supplied.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The actual enriched identity commutes with the SAME canonical unit and closed comparison. -/
@[reassoc] theorem comparison_identity (A : C) :
    inv (terminalComparison F) ≫ F.map (MonoidalClosed.id A) ≫ (comparison F A).app A =
      MonoidalClosed.id (F.obj A) := by
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  have hμ (Y Z : C) : Functor.LaxMonoidal.μ F Y Z = inv (prodComparison F Y Z) := by
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
    apply IsIso.eq_inv_of_hom_inv_id
    rw [← prodComparisonIso_hom]
    exact Iso.hom_inv_id _
  have hε : Functor.LaxMonoidal.ε F = inv (terminalComparison F) := by
    rw [Functor.Monoidal.ε_of_cartesianMonoidalCategory]
    apply IsIso.eq_inv_of_hom_inv_id
    rw [← preservesTerminalIso_hom]
    exact Iso.hom_inv_id _
  rw [MonoidalClosed.id_eq, comparison_curry]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.id_eq, uncurry_curry]
  rw [← hε, ← hμ]
  exact (Functor.LaxMonoidal.right_unitality F A).symm

end CategoryTheory.MonoidalClosedComparison
