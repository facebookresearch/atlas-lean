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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-!
# Pointwise evaluation of inverse naturality

The generic bend Iso evaluates to the bend formed from the actual appEquiv
choices and the actual modIsoApp of the forward square.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {P₀ Q₀ P₁ Q₁ : A ⥤ᵖ B}

/-- Evaluating the full generic inverse-naturality Iso agrees with the same
construction from the actual pointwise equivalences and evaluated forward
square.  `HEq` retains the native category receivers on both sides. -/
theorem modIsoApp_inverseNaturalityIso_heq
    (eX : Bicategory.Equivalence P₀ Q₀)
    (eY : Bicategory.Equivalence P₁ Q₁)
    (p : P₀ ⟶ P₁) (q : Q₀ ⟶ Q₁)
    (n : p ≫ eY.hom ≅ eX.hom ≫ q) (a : A) :
    HEq
      (modIsoApp
        (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
          eX.toSpecified eY.toSpecified p q n) a)
      (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
        (eX.appEquiv a).toSpecified (eY.appEquiv a).toSpecified
        (p.app a) (q.app a) (modIsoApp n a)) := by
  unfold Bicategory.SpecifiedEquivalence.inverseNaturalityIso
  dsimp only [Bicategory.SpecifiedEquivalence.bendL,
    Bicategory.SpecifiedEquivalence.bendR]
  with_unfolding_all exact HEq.rfl

end CategoryTheory.Pseudofunctor
