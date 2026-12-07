/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate.Unbend

/-!
# Public chosen mate and bend/unbend compatibility

These examples use the original square and the chosen adjoint-equivalence data
through the public API, without importing private declarations.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w v u

section

variable {B : Type u} [Bicategory.{w, v} B]

example {a b c d : B} (eX : a ≌ b) (eY : c ≌ d) (p : a ⟶ c) (q : b ⟶ d)
    (N : p ≫ eY.hom ≅ eX.hom ≫ q) :
    (SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q N).inv =
      mateEquiv eX.toAdjunction eY.toAdjunction N.hom :=
  Equivalence.inverseNaturalityIso_inv_eq_mate eX eY p q N

example {a b c : B} (e : a ≌ b) {q : b ⟶ c} {r : a ⟶ c} (N : e.hom ≫ q ≅ r) :
    whiskerLeftIso e.hom (e.toSpecified.bendL N) ≪≫ (α_ e.hom e.inv r).symm ≪≫
        whiskerRightIso e.unit.symm r ≪≫ λ_ r = N :=
  Equivalence.unbendL_bendL e N

example {a b c : B} (e : a ≌ b) {q : b ⟶ c} {r : a ⟶ c} (N : q ≅ e.inv ≫ r) :
    e.toSpecified.bendL
      (whiskerLeftIso e.hom N ≪≫ (α_ e.hom e.inv r).symm ≪≫
        whiskerRightIso e.unit.symm r ≪≫ λ_ r) = N :=
  Equivalence.bendL_unbendL e N

example {a b c : B} (e : b ≌ c) {p : a ⟶ b} {r : a ⟶ c} (N : p ≫ e.hom ≅ r) :
    whiskerRightIso (e.toSpecified.bendR N) e.hom ≪≫ α_ r e.inv e.hom ≪≫
        whiskerLeftIso r e.counit ≪≫ ρ_ r = N :=
  Equivalence.unbendR_bendR e N

example {a b c : B} (e : b ≌ c) {p : a ⟶ b} {r : a ⟶ c} (N : p ≅ r ≫ e.inv) :
    e.toSpecified.bendR
      (whiskerRightIso N e.hom ≪≫ α_ r e.inv e.hom ≪≫
        whiskerLeftIso r e.counit ≪≫ ρ_ r) = N :=
  Equivalence.bendR_unbendR e N

end
