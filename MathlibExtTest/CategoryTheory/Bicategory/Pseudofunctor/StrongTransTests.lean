/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
import Batteries.Tactic.Lint
/-!
# Strong transformation base API tests

Verifies extensionality and reassociation lemmas elaborate.
-/
namespace CategoryTheory.Pseudofunctor.StrongTrans.Tests

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable {F G : B ⥤ᵖ C} (η : F ⟶ G)

-- st_ext with reflexive hypotheses gives rfl equality
example : η = η := st_ext rfl HEq.rfl

-- st_hext with reflexive hypotheses gives HEq.rfl
example : HEq (η : StrongTrans F G) η := st_hext rfl rfl HEq.rfl HEq.rfl

-- Existing StrongTransExt ext' still works
example : η = η := StrongTrans.ext' rfl (fun _ => HEq.rfl)

-- Prod component lemmas reduce by rfl
example {P Q : Type*} [Bicategory P] [Bicategory Q] (x y z : P × Q)
    (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = f.1 ≫ g.1 :=
  Bicategory.Prod.comp_fst f g

#print axioms st_ext
#print axioms st_hext
#print axioms pfWhiskerLeft_comp_pf
#print axioms pfWhiskerRight_comp_pf
#print axioms pfWhiskerRight_pfWhiskerLeft

end CategoryTheory.Pseudofunctor.StrongTrans.Tests


namespace CategoryTheory.Pseudofunctor.StrongTrans.InverseNaturalityTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wSource vSource uSource wTarget vTarget uTarget

variable {B : Type uSource} [Bicategory.{wSource, vSource} B]
variable {C : Type uTarget} [Bicategory.{wTarget, vTarget} C]
variable {F G : B ⥤ᵖ C}

example (α : F ⟶ G) (a : B) :
    (α.naturality (𝟙 a)).inv ≫ (F.mapId a).hom ▷ α.app a =
      α.app a ◁ (G.mapId a).hom ≫ (ρ_ (α.app a)).hom ≫ (λ_ (α.app a)).inv :=
  naturality_id_inv_whiskerRight α a

example (α : F ⟶ G) {x y z : B} (u : x ⟶ y) (v : y ⟶ z) :
    (α.naturality (u ≫ v)).inv ≫ (F.mapComp u v).hom ▷ α.app z =
      α.app x ◁ (G.mapComp u v).hom ≫ (α_ _ _ _).inv ≫
        (α.naturality u).inv ▷ G.map v ≫ (α_ _ _ _).hom ≫
          F.map u ◁ (α.naturality v).inv ≫ (α_ _ _ _).inv :=
  naturality_comp_inv_whiskerRight α u v

/-- The identity cap balance retains an arbitrary target whisker. -/
example (α : F ⟶ G) (a : B) {z : C} (k : G.obj a ⟶ z) :
    ((α.naturality (𝟙 a)).inv ≫ (F.mapId a).hom ▷ α.app a ≫
        (λ_ (α.app a)).hom) ▷ k =
      (α.app a ◁ (G.mapId a).hom ≫ (ρ_ (α.app a)).hom) ▷ k := by
  have h := congrArg
    (fun gamma => (gamma ≫ (λ_ (α.app a)).hom) ▷ k)
    (naturality_id_inv_whiskerRight α a)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

end CategoryTheory.Pseudofunctor.StrongTrans.InverseNaturalityTests

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_inv_whiskerRight,
    ``CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp_inv_whiskerRight]
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"neutral inverse-naturality audit: public={declarations.size}"
