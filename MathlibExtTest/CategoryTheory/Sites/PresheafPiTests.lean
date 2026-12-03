/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.PresheafPi

/-!
# Consumers of pointwise products and powers

The category, value, and family universes are independent. Empty products glue even for an
arbitrary presieve; the factor hypotheses are vacuous. The other clients use a nonconstant family
and its restriction maps, as well as the source's constant-family power case.
-/

open CategoryTheory

universe u v w wι

namespace MathlibExtTest.CategoryTheory.Sites.PresheafPiTests

variable {C : Type u} [Category.{v} C] {ι : Type wι}

example (P : ι → Cᵒᵖ ⥤ Type w) {Q R : Cᵒᵖ} (f : Q ⟶ R)
    (s : (Presheaf.pi P).obj Q) (i : ι) :
    (Presheaf.pi P).map f s i = (P i).map f (s i) := rfl

example (P : ι → Cᵒᵖ ⥤ Type w) {Q R S : Cᵒᵖ} (f : Q ⟶ R) (g : R ⟶ S)
    (s : (Presheaf.pi P).obj Q) (i : ι) :
    (Presheaf.pi P).map (f ≫ g) s i = (P i).map g ((P i).map f (s i)) := by
  change (P i).map (f ≫ g) (s i) = (P i).map g ((P i).map f (s i))
  rw [(P i).map_comp]
  rfl

example (P : ι → Cᵒᵖ ⥤ Type w) {X : C} (R : Presieve X)
    (hP : ∀ i, R.IsSheafFor (P i)) : R.IsSheafFor (Presheaf.pi P) :=
  Presheaf.pi_isSheafFor P R hP

example (P : Cᵒᵖ ⥤ Type w) {X : C} (R : Presieve X) (hP : R.IsSheafFor P) :
    R.IsSheafFor (Presheaf.pi (fun _ : ι ↦ P)) :=
  Presheaf.pi_isSheafFor _ R (fun _ ↦ hP)

example (P : PEmpty.{wι + 1} → Cᵒᵖ ⥤ Type w) {X : C} (R : Presieve X) :
    R.IsSheafFor (Presheaf.pi P) :=
  Presheaf.pi_isSheafFor P R (fun i ↦ PEmpty.elim i)

example (P Q : Cᵒᵖ ⥤ Type w) {X : C} (R : Presieve X)
    (hP : R.IsSheafFor P) (hQ : R.IsSheafFor Q) :
    R.IsSheafFor (Presheaf.pi (fun b : Bool ↦ if b then P else Q)) := by
  apply Presheaf.pi_isSheafFor
  intro b
  cases b
  · exact hQ
  · exact hP

end MathlibExtTest.CategoryTheory.Sites.PresheafPiTests
