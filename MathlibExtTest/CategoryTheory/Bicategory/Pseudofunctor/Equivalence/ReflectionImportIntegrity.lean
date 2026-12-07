/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.EqToHom
import MathlibExt.CategoryTheory.Bicategory.HEq
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityStrongComponents
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Reflection
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransIsoComponentExt
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Coherence
import MathlibExtTest.CategoryTheory.Bicategory.HEqTests
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.TransportTests
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.WhiskeringTests
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.WhiskerHEqTests

/-!
# Complete public imports of equivalence reflection and transport

The existing importing tests remain whole. These examples consume complete
equivalence and strong-transformation records, including the given quasi-inverse
and transported unit/counit data, across independent bicategory universes.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace MathlibExtTest.Bicategory.Equivalence.ReflectionImportIntegrity

noncomputable section

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

example (L : B ⥤ᵖ C) (Q : L.QuasiInverse) {F G : A ⥤ᵖ B}
    (e : Bicategory.Equivalence (F.comp L) (G.comp L)) :
    Bicategory.Equivalence F G :=
  Pseudofunctor.QuasiInverse.reflectEquivalence L Q e

example {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : Bicategory.Equivalence a₀ b₀) :
    Bicategory.Equivalence a₁ b₁ :=
  Bicategory.Equivalence.rebase ha.symm hb.symm e

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C}
    (e : Bicategory.Equivalence G H) :
    Bicategory.Equivalence (F.comp G) (F.comp H) :=
  Pseudofunctor.equivPfWhiskerLeft F e

example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (F.comp H) (G.comp H) :=
  Pseudofunctor.equivPfWhiskerRight H e

example (F : B ⥤ᵖ C) {a b : B} (e : Bicategory.Equivalence a b) :
    Bicategory.Equivalence (F.obj a) (F.obj b) :=
  Pseudofunctor.mapEquivalenceViaAdjunction F e

example {F G : A ⥤ᵖ B} (h : F = G) : F ⟶ G :=
  Pseudofunctor.equalityStrong h

example {F G : A ⥤ᵖ B} (h : F = G) (a : A) :
    Bicategory.Equivalence (F.obj a) (G.obj a) :=
  Pseudofunctor.equalityStrongPoint h a

end
end MathlibExtTest.Bicategory.Equivalence.ReflectionImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.QuasiInverse.reflectEquivalence
#print axioms CategoryTheory.Pseudofunctor.mapEquivalenceViaAdjunction
