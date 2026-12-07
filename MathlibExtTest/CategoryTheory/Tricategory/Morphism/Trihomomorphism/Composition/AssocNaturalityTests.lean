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

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.AssocNaturality

/-!
# Associator naturality preservation tests

Compile-time clients pinning the public omega-naturality Iso packets and
their endpoint-explicit dressed square.
-/

namespace CategoryTheory.Tricategory.AssocNaturalityTests

open Bicategory TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]

section Data

variable (F : TrihomData S T)
variable {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
variable (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h')

example : (TrihomData.omegaSrcNatIso F u₁ u₂ u₃).hom =
    F.omegaSrcNat u₁ u₂ u₃ :=
  TrihomData.omegaSrcNatIso_hom F u₁ u₂ u₃

example : (TrihomData.omegaTgtNatIso F u₁ u₂ u₃).hom =
    F.omegaTgtNat u₁ u₂ u₃ :=
  TrihomData.omegaTgtNatIso_hom F u₁ u₂ u₃

end Data

section Cells

variable (F : TrihomCells S T)
variable {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
variable (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h')

example : IsoDressedEq₂
    (whiskerLeftIso
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃)
      (F.omega f' g' h'))
    (whiskerRightIso (F.omega f g h)
      (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))
    (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃).hom
    (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃).hom :=
  TrihomCells.omega_naturality_dressed F u₁ u₂ u₃

end Cells

#print axioms CategoryTheory.Tricategory.TrihomData.omegaSrcNatIso_hom
#print axioms CategoryTheory.Tricategory.TrihomData.omegaTgtNatIso_hom
#print axioms CategoryTheory.Tricategory.TrihomCells.omega_naturality_dressed

end CategoryTheory.Tricategory.AssocNaturalityTests
