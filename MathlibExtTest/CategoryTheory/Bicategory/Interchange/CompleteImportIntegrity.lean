/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Interchange.Audit
import MathlibExt.CategoryTheory.Bicategory.Interchange.Prove
import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized
import MathlibExtTest.CategoryTheory.Bicategory.Interchange.AuditTests
import MathlibExtTest.CategoryTheory.Bicategory.Interchange.NormalizedTests
import MathlibExtTest.CategoryTheory.Bicategory.Interchange.ProveNegative
import MathlibExtTest.CategoryTheory.Bicategory.Interchange.ProveTests

/-!
# Complete importing client for interchange normalization

The original positive and refusal tests remain whole. These additional clients
use the exported tactics in an independent module and retain arbitrary two-cells,
chosen inverse Isos, weak endpoint coherence and independent bicategory universes.
-/

namespace MathlibExtTest.Bicategory.Interchange.CompleteImportIntegrity
open CategoryTheory CategoryTheory.Bicategory

universe u v w uC vC wC uD vD wD
variable {B : Type u} [Bicategory.{w, v} B]

example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange

example {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    𝟙 (f ≫ h) ⊗≫ f ◁ θ ⊗≫ η ▷ i ⊗≫ 𝟙 (g ≫ i) = η ▷ h ≫ g ◁ θ := by
  interchange_normalized

example {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_normalized

section IndependentMapUniverses
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

example (F : PrelaxFunctor C D) {a b : C} {s t : a ⟶ b}
    (e : s ≅ t) {c : D} {k k' : F.obj b ⟶ c} (θ : k ⟶ k') :
    F.map₂ e.hom ▷ k ≫ F.map t ◁ θ ≫ F.map₂ e.inv ▷ k' = F.map s ◁ θ := by
  interchange_normalized
end IndependentMapUniverses

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (h : f = f) :
    eqToHom h ≫ η = η := by
  fail_if_success interchange
  interchange_transport

end MathlibExtTest.Bicategory.Interchange.CompleteImportIntegrity

#check @CategoryTheory.Interchange.swap_blocks
#check @CategoryTheory.Interchange.cancel_block
#check @CategoryTheory.Interchange.map₂_inv_pair
#print axioms CategoryTheory.Interchange.swap_blocks
#print axioms CategoryTheory.Interchange.cancel_block
#print axioms CategoryTheory.Interchange.map₂_inv_pair
