/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Scalar open-box lifting for coherent Hom cubes

For a subcomplex A of X, the upper open box is
A times the interval union X times its upper endpoint. Its inclusion is
an anodyne extension by the pinned scalar pushout-product theorem. Every
map from that box into a Kan complex has an extension with
the exact restriction equation.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.OpenBox

/-- For any subcomplex `A` of `X`, the upper box is `(A × Δ[1]) ∪ (X × Λ[1, 1])` inside `X × Δ[1]`.
-/
def upper {X : SSet.{u}} (A : X.Subcomplex) : (X ⊗ Δ[1]).Subcomplex :=
  A.unionProd (Λ[1, (1 : Fin 2)])

/-- This scalar inclusion has the left lifting property against all scalar
fibrations. -/
theorem upper_anodyne {X : SSet.{u}} (A : X.Subcomplex) :
    SSet.anodyneExtensions (upper A).ι :=
  SSet.anodyneExtensions_unionProd_ι A Λ[1, (1 : Fin 2)] (SSet.anodyneExtensions.horn_ι _)

open SSet.modelCategoryQuillen in
/-- Any upper open-box map into a Kan complex extends on the scalar product. -/
theorem exists_fill {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : ∃ g : X ⊗ Δ[1] ⟶ Y, (upper A).ι ≫ g = f := by
  let _ : HasLiftingProperty (upper A).ι (terminal.from Y) :=
    upper_anodyne A _ (by rwa [← HomotopicalAlgebra.fibration_iff])
  let sq : CommSq f (upper A).ι (terminal.from Y) (terminal.from (X ⊗ Δ[1])) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The chosen scalar open-box extension. -/
def fill {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : X ⊗ Δ[1] ⟶ Y :=
  (exists_fill A f).choose

/-- The extension retains the box restriction, not just its vertices. -/
theorem fill_restrict {X Y : SSet.{u}} (A : X.Subcomplex) [SSet.KanComplex Y]
    (f : (upper A : SSet) ⟶ Y) : (upper A).ι ≫ fill A f = f :=
  (exists_fill A f).choose_spec

end CategoryTheory.CoherentRealization.OpenBox
