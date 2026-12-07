/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor

/-!
# Prescribed-object strict functor tests

Public-client checks for extensionality, identity and diagrammatic composition, and the bridge to
Mathlib's `StrictPseudofunctor`.
-/

namespace CategoryTheory.Gray.StrictFunctorTests

open Bicategory

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
variable {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]
variable {C : Type uC} [Bicategory.{wC, vC} C] [Bicategory.Strict C]

/-! ## Extensionality -/

/-- A copy whose data fields are definitionally unchanged but whose six law proofs are supplied
independently. -/
def copy {obj : A → C} (F : StrictFunctor A C obj) : StrictFunctor A C obj where
  map := F.map
  map₂ := F.map₂
  map_id a := by simpa only using F.map_id a
  map_comp f g := by simpa only using F.map_comp f g
  map₂_id f := by simpa only using F.map₂_id f
  map₂_comp η θ := by simpa only using F.map₂_comp η θ
  map₂_whiskerLeft := by
    intro a b c f g g' β
    simpa only using F.map₂_whiskerLeft f β
  map₂_whiskerRight := by
    intro a b c f f' α g
    simpa only using F.map₂_whiskerRight α g

/-- `StrictFunctor.ext` compares only the two data fields, not the law proofs. -/
example {obj : A → C} (F : StrictFunctor A C obj) : copy F = F := by
  apply StrictFunctor.ext
  · intro a a' f
    rfl
  · intro a a' f g η
    exact HEq.rfl

/-- The ext tactic finds the public extensionality theorem. -/
example {obj : A → C} (F : StrictFunctor A C obj) : copy F = F := by
  ext
  · rfl
  · exact HEq.rfl

/-! ## Identity and composition -/

/-- The generated identity-map projection exposes the definitional 1-cell action. -/
example {a a' : A} (f : a ⟶ a') : (StrictFunctor.id (A := A)).map f = f :=
  StrictFunctor.id_map f

/-- The generated identity-map₂ projection exposes the definitional 2-cell action. -/
example {a a' : A} {f g : a ⟶ a'} (η : f ⟶ g) :
    (StrictFunctor.id (A := A)).map₂ η = η :=
  StrictFunctor.id_map₂ η

variable {objF : A → B} {objG : B → C}
variable (F : StrictFunctor A B objF) (G : StrictFunctor B C objG)

/-- Composition is diagrammatic: first `F`, then `G`.  Independent endpoint types make the reverse
order ill-typed, so this generic assertion pins the order without a bespoke fixture. -/
example {a a' : A} (f : a ⟶ a') : (F.comp G).map f = G.map (F.map f) :=
  StrictFunctor.comp_map F G f

/-- Diagrammatic order at the 2-cell level. -/
example {a a' : A} {f g : a ⟶ a'} (η : f ⟶ g) :
    (F.comp G).map₂ η = G.map₂ (F.map₂ η) :=
  StrictFunctor.comp_map₂ F G η

/-! ## Mathlib bridge -/

variable {obj : A → C} (H : StrictFunctor A C obj)

/-- The bridge retains the prescribed object action definitionally. -/
example (a : A) : H.toStrictPseudofunctor.obj a = obj a := rfl

/-- The bridge retains the 1-cell action definitionally. -/
example {a a' : A} (f : a ⟶ a') : H.toStrictPseudofunctor.map f = H.map f := rfl

/-- The bridge retains the 2-cell action definitionally. -/
example {a a' : A} {f g : a ⟶ a'} (η : f ⟶ g) :
    H.toStrictPseudofunctor.map₂ η = H.map₂ η := rfl

/-- The bridge exposes the strict identity equality in the same orientation. -/
example (a : A) : H.toStrictPseudofunctor.map_id a = H.map_id a := rfl

/-- The bridge exposes the strict composition equality in the same orientation. -/
example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    H.toStrictPseudofunctor.map_comp f g = H.map_comp f g := rfl

/-- The pseudofunctor identity compositor points from the mapped identity to the target identity. -/
example (a : A) : H.toStrictPseudofunctor.mapId a = eqToIso (H.map_id a) := rfl

/-- The pseudofunctor composition compositor points from the mapped composite to the composite of
the mapped 1-cells. -/
example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    H.toStrictPseudofunctor.mapComp f g = eqToIso (H.map_comp f g) := rfl

end CategoryTheory.Gray.StrictFunctorTests
