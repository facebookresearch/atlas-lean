/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Upper-box inclusions and Kan lifting

For a subcomplex A of a simplicial set X, the upper box in X × Δ[1] is A × Δ[1] ∪ X × {1}. Its
inclusion is anodyne by the pushout-product theorem. Maps from this box to a Kan complex admit
extensions with the prescribed restriction; a chosen extension and its restriction equation are
provided.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.OpenBox

/-- The subcomplex A × Δ[1] ∪ X × {1} of X × Δ[1]. -/
def upper {X : SSet.{u}} (A : X.Subcomplex) : (X ⊗ Δ[1]).Subcomplex :=
  A.unionProd (Λ[1, (1 : Fin 2)])

/-- For any subcomplex A of X, its upper-box inclusion is anodyne. -/
theorem upper_anodyne {X : SSet.{u}} (A : X.Subcomplex) :
    SSet.anodyneExtensions (upper A).ι :=
  SSet.anodyneExtensions_unionProd_ι A Λ[1, (1 : Fin 2)] (SSet.anodyneExtensions.horn_ι _)

open SSet.modelCategoryQuillen in
/-- A map from the upper box to a Kan complex Y extends to X × Δ[1]. -/
theorem exists_fill {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : ∃ g : X ⊗ Δ[1] ⟶ Y, (upper A).ι ≫ g = f := by
  let _ : HasLiftingProperty (upper A).ι (terminal.from Y) :=
    upper_anodyne A _ (by rwa [← HomotopicalAlgebra.fibration_iff])
  let sq : CommSq f (upper A).ι (terminal.from Y) (terminal.from (X ⊗ Δ[1])) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Choose an extension to X × Δ[1] of the upper-box map into a Kan complex. -/
def fill {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : X ⊗ Δ[1] ⟶ Y :=
  (exists_fill A f).choose

/-- The chosen upper-box extension restricts to the given map f. -/
theorem fill_restrict {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : (upper A).ι ≫ fill A f = f :=
  (exists_fill A f).choose_spec

end CategoryTheory.CoherentRealization.OpenBox
