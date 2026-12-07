/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Omega

/-!
# Typed clients for the composite omega of two trihomomorphisms

The composite comparison `compOmega` is assembled from three typed stages. On
`K = comp F G`, `compOmegaExpand` rewrites `K.omegaSrc f g h` as a `G`-prefix of
two `χ^G` factors followed by `G.map₂ (F.omegaSrc f g h)`; `compOmegaMiddle`
converts that word, first through `G.map₃Iso (F.omega f g h)` and then through
`G.omega` at `(F.map₁ f, F.map₁ g, F.map₁ h)`; `compOmegaCollapse` returns the
result to `K.omegaTgt f g h`.

These clients name every exported declaration and check the stages and the
assembled comparison at the module's own generality: three tricategory data
carriers in independent universe groups, arbitrary objects and 1-cells, and no
hypothesis the library does not take.

The staged factorisation is stated as it is defined, so the three comparisons
`compOmegaExpand`, `compOmegaMiddle` and `compOmegaCollapse` stay separately
usable, as do the two equalities relating the middle comparison to its
post-`F.omega` and pre-`G.omega` forms.
-/

namespace MathlibExtTest.TrihomCompositionOmega

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Tricategory CategoryTheory.Tricategory.TrihomCells

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

section Visibility

/-! ### Exported names -/

#check @CategoryTheory.Tricategory.TrihomCells.omegaPrefixSrc
#check @CategoryTheory.Tricategory.TrihomCells.omegaPrefixTgt
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaExpand
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddle
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleAfterFOmega
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddle_eq_after_fomega
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleBeforeGOmega
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleGOmega
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleAfterFOmega_eq_before_gomega
#check @CategoryTheory.Tricategory.TrihomCells.compOmegaCollapse
#check @CategoryTheory.Tricategory.TrihomCells.compOmega

end Visibility

section Clients

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- The composite omega is an isomorphism between the composite's own omega
endpoints, for arbitrary composable 1-cells. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
      (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h :=
  compOmega F G f g h

/-- Its forward map. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ⟶
      (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h :=
  (compOmega F G f g h).hom

/-- Its inverse, in the opposite orientation. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h ⟶
      (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h :=
  (compOmega F G f g h).inv

/-- The three stages compose to the whole comparison, by definition. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    compOmega F G f g h =
      compOmegaExpand F G f g h ≪≫ compOmegaMiddle F G f g h ≪≫
        compOmegaCollapse F G f g h :=
  rfl

/-- The middle comparison is the mapped `F.omega` whiskered under the prefix,
followed by the remaining formation and `G.omega` stages. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    compOmegaMiddle F G f g h =
      whiskerLeftIso (omegaPrefixSrc F G f g h)
          (G.map₃Iso (F.omega f g h)) ≪≫
        compOmegaMiddleAfterFOmega F G f g h :=
  compOmegaMiddle_eq_after_fomega F G f g h

/-- After the mapped `F.omega`, the remaining comparison is the formation
stage followed by the final `G.omega` stage. -/
example (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    compOmegaMiddleAfterFOmega F G f g h =
      compOmegaMiddleBeforeGOmega F G f g h ≪≫
        compOmegaMiddleGOmega F G f g h :=
  compOmegaMiddleAfterFOmega_eq_before_gomega F G f g h

end Clients

section Axioms

#print axioms CategoryTheory.Tricategory.TrihomCells.compOmega
#print axioms CategoryTheory.Tricategory.TrihomCells.compOmegaMiddle_eq_after_fomega
#print axioms CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleAfterFOmega_eq_before_gomega

end Axioms

end MathlibExtTest.TrihomCompositionOmega
