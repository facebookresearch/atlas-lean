/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.DeltaNaturality

/-!
# Typed client for the naturality of the composite delta

The composite right-unit modification `δ^{G∘F}` is natural in 2-cells of the
source. This client names the module's exported declaration and restates that
naturality square at the module's own generality — three tricategory data
carriers in independent universe groups, arbitrary objects and 1-cells and an
arbitrary 2-cell — as a statement about the composite's own source and target
naturality maps, with no hypothesis the library does not take.
-/

namespace MathlibExtTest.TrihomCompositionDelta

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData CategoryTheory.TricategoryCells
open CategoryTheory.Tricategory CategoryTheory.Tricategory.TrihomData
open CategoryTheory.Tricategory.TrihomCells
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

#check @CategoryTheory.Tricategory.TrihomCells.compDelta_naturality

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- The composite right-unit modification is natural in an arbitrary 2-cell of
the source tricategory data. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.map₂ u ◁ (compDelta F G f').hom) ≫ K.deltaTgtNat u =
      K.deltaSrcNat u ≫ (compDelta F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b) :=
  compDelta_naturality F G u

#print axioms CategoryTheory.Tricategory.TrihomCells.compDelta_naturality

end MathlibExtTest.TrihomCompositionDelta
