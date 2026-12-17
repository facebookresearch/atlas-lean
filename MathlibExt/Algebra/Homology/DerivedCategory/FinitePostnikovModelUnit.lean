/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# The derived unit on finite smart-truncation models

For fixed finite cutoffs `a,b`, smart truncation sends every unbounded cochain
complex to a bounded-below complex. Whiskering the native derived unit with
this actual functor gives a natural comparison on those models. No injectivity,
quasi-isomorphism or derived-target comparison is assumed for the input.
-/

@[expose] public section

namespace DerivedCategory.FinitePostnikov

open CategoryTheory Category Limits ComplexShape.Embedding

variable {C : Type*} [Category* C] [Abelian C]

/-- The actual cochain model obtained by first truncating at `≤ b−1`
and then at `≥ a`, functorially in an arbitrary unbounded complex. -/
noncomputable def modelFunctor (a b : ℤ) :
    CochainComplex C ℤ ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift
    ((embeddingUpIntLE (b - 1)).truncLEFunctor C ⋙
      (embeddingUpIntGE a).truncGEFunctor C)
    (fun K ↦ ⟨a, inferInstance⟩)

variable {D : Type*} [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The original derived unit on the functorial finite smart-truncation
models, with its source and target localization functors retained. -/
noncomputable def modelDerivedUnit (a b : ℤ) :
    (modelFunctor a b ⋙ F.mapCochainComplexPlus) ⋙ DerivedCategory.Plus.Q ⟶
      (modelFunctor a b ⋙ DerivedCategory.Plus.Q) ⋙ F.rightDerivedFunctorPlus :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (modelFunctor a b) F.rightDerivedFunctorPlusUnit ≫
      (Functor.associator _ _ _).inv

/-- The finite-model unit commutes with every original cochain map. -/
@[reassoc]
lemma modelDerivedUnit_naturality (a b : ℤ)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Plus.Q.map
        (F.mapCochainComplexPlus.map ((modelFunctor a b).map f)) ≫
          (modelDerivedUnit F a b).app L =
      (modelDerivedUnit F a b).app K ≫ F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((modelFunctor a b).map f)) :=
  (modelDerivedUnit F a b).naturality f

end DerivedCategory.FinitePostnikov
