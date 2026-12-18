/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Native derived coefficient rows with their actual maps

Let $S$ be a short complex of coefficient functors $C\to E$, with each of
its three functors admitting the native total right-derived functor for $W$.
The native derived transformations of $S.f,S.g$ give an actual short complex
at each object of the localized category. The original zero-composite equation
and native right-derived uniqueness prove that its two arrows compose to zero.

Native naturality gives a functor from the localized category to short complexes.
It keeps the actual three derived coefficient functors and their original unit
maps. No derived exactness or comparison-isomorphism premise enters the construction.
All category object and morphism universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]

/-- **A zero original coefficient induces the zero native derived coefficient map.**
The original-unit component equation is zero, and native right-derived uniqueness
then determines the whole transformation. No additive derived-functor factory is assumed.

Source: derived here. -/
theorem rightDerivedCoefficientNatTrans_zero (T₀ T₁ : C ⥤ E)
    [T₀.HasRightDerivedFunctor W] [T₁.HasRightDerivedFunctor W] :
    rightDerivedNatTrans (T₀.totalRightDerived L W) (T₁.totalRightDerived L W)
      (T₀.totalRightDerivedUnit L W) (T₁.totalRightDerivedUnit L W) W (0 : T₀ ⟶ T₁) = 0 := by
  apply (T₀.totalRightDerived L W).rightDerived_ext (T₀.totalRightDerivedUnit L W) W
    (T₁.totalRightDerived L W)
  ext X
  have hs := rightDerivedNatTrans_app (T₀.totalRightDerived L W) (T₁.totalRightDerived L W)
    (T₀.totalRightDerivedUnit L W) (T₁.totalRightDerivedUnit L W) W (0 : T₀ ⟶ T₁) X
  simpa only [NatTrans.comp_app, whiskerLeft_app, NatTrans.app_zero, zero_comp, comp_zero] using hs

variable (S : ShortComplex (C ⥤ E))
  [S.X₁.HasRightDerivedFunctor W] [S.X₂.HasRightDerivedFunctor W]
  [S.X₃.HasRightDerivedFunctor W]

/-- **The original coefficient short complex gives its actual native derived row.**
At $X\in D$, the arrows are $(R(S.f))_X$ and $(R(S.g))_X$ between the
three native total right-derived coefficient values. Their composite is zero
because native derived transformations preserve composition and the original zero map.

Source: derived here. -/
def rightDerivedCoefficientShortComplex (X : D) : ShortComplex E := by
  let R₁ := S.X₁.totalRightDerived L W
  let R₂ := S.X₂.totalRightDerived L W
  let R₃ := S.X₃.totalRightDerived L W
  let α₁ := S.X₁.totalRightDerivedUnit L W
  let α₂ := S.X₂.totalRightDerivedUnit L W
  let α₃ := S.X₃.totalRightDerivedUnit L W
  let ρ₁₂ := rightDerivedNatTrans R₁ R₂ α₁ α₂ W S.f
  let ρ₂₃ := rightDerivedNatTrans R₂ R₃ α₂ α₃ W S.g
  have hz : ρ₁₂ ≫ ρ₂₃ = 0 := by
    rw [rightDerivedNatTrans_comp, S.zero, rightDerivedCoefficientNatTrans_zero]
  exact ShortComplex.mk (ρ₁₂.app X) (ρ₂₃.app X) (by
    simpa only [NatTrans.comp_app, NatTrans.app_zero] using congrArg (fun m => m.app X) hz)

/-- **Localized morphisms give the actual three-component derived coefficient row maps.**
For $a:X\to Y$, the components are the three native derived functor images of $a$.
Native naturality of the two derived transformations proves both short-complex squares.

Source: derived here. -/
def rightDerivedCoefficientShortComplexMap {X Y : D} (a : X ⟶ Y) :
    rightDerivedCoefficientShortComplex L W S X ⟶ rightDerivedCoefficientShortComplex L W S Y := by
  let R₁ := S.X₁.totalRightDerived L W
  let R₂ := S.X₂.totalRightDerived L W
  let R₃ := S.X₃.totalRightDerived L W
  let ρ₁₂ := rightDerivedNatTrans R₁ R₂ (S.X₁.totalRightDerivedUnit L W)
    (S.X₂.totalRightDerivedUnit L W) W S.f
  let ρ₂₃ := rightDerivedNatTrans R₂ R₃ (S.X₂.totalRightDerivedUnit L W)
    (S.X₃.totalRightDerivedUnit L W) W S.g
  exact ShortComplex.homMk (R₁.map a) (R₂.map a) (R₃.map a)
    (ρ₁₂.naturality a) (ρ₂₃.naturality a)

/-- **The native derived coefficient rows form an actual localized short-complex functor.**
Its objects and maps are the constructed rows and their original three-component
derived maps. Identity and composition follow from the three native derived functors,
with no row exactness or chosen model outcome assumed.

Source: derived here. -/
def rightDerivedCoefficientRowFunctor : D ⥤ ShortComplex E where
  obj X := rightDerivedCoefficientShortComplex L W S X
  map a := rightDerivedCoefficientShortComplexMap L W S a
  map_id X := by
    ext
    · exact (S.X₁.totalRightDerived L W).map_id X
    · exact (S.X₂.totalRightDerived L W).map_id X
    · exact (S.X₃.totalRightDerived L W).map_id X
  map_comp a b := by
    ext
    · exact (S.X₁.totalRightDerived L W).map_comp a b
    · exact (S.X₂.totalRightDerived L W).map_comp a b
    · exact (S.X₃.totalRightDerived L W).map_comp a b

end CategoryTheory.Functor
