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

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.DressedEq
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.NaturalityTools

/-!
# Associator naturality preservation

Iso-level source and target omega-naturality packets, together with the
endpoint-explicit dressed square supplied by a trihomomorphism's omega
naturality law.
-/

@[expose] public section

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

namespace TrihomCells

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]

/-- Omega naturality as a dressed square with explicit source and target
omega whiskering Isos. -/
theorem omega_naturality_dressed (F : TrihomCells S T)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    IsoDressedEq₂
      (whiskerLeftIso
        ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃)
        (F.omega f' g' h'))
      (whiskerRightIso (F.omega f g h)
        (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))
      (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃).hom
      (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃).hom := by
  constructor
  simp only [Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  rw [TrihomData.omegaSrcNatIso_hom, TrihomData.omegaTgtNatIso_hom]
  exact F.omega_naturality u₁ u₂ u₃

end TrihomCells

end CategoryTheory.Tricategory
