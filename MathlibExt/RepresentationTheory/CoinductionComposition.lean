/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Actual coinduction composition

Restriction along a composite group homomorphism is the composite of the
native restriction functors. Compose their actual coinduction adjunctions
and use uniqueness of the right adjoint. The resulting comparison has an
explicit counit equation and is natural in the original coefficient maps.
No comparison isomorphism or coherence equality is supplied as an input.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace Rep

variable {k G H J : Type u} [CommRing k] [Group G] [Group H] [Group J]
variable (f : G →* H) (g : H →* J)

/-- Coinduction along a composite is compared through the actual native adjunctions. -/
def coinductionCompIso :
    (coindFunctor k f : Rep.{u} k G ⥤ Rep.{u} k H) ⋙ coindFunctor k g ≅
      coindFunctor k (g.comp f) := by
  let a := (resCoindAdjunction k g).comp (resCoindAdjunction k f)
  change resFunctor (g.comp f) ⊣ (coindFunctor k f ⋙ coindFunctor k g) at a
  exact a.rightAdjointUniq (resCoindAdjunction k (g.comp f))

/-- Evaluation through the direct counit equals the two original counit maps. -/
@[reassoc]
lemma coinductionCompIso_counit (A : Rep.{u} k G) :
    (resFunctor (g.comp f)).map ((coinductionCompIso (k := k) f g).hom.app A) ≫
        (resCoindAdjunction k (g.comp f)).counit.app A =
      (resFunctor f).map ((resCoindAdjunction k g).counit.app ((coindFunctor k f).obj A)) ≫
        (resCoindAdjunction k f).counit.app A := by
  simpa only [Adjunction.comp_counit_app] using
    ((resCoindAdjunction k g).comp (resCoindAdjunction k f)).
      rightAdjointUniq_hom_app_counit (resCoindAdjunction k (g.comp f)) A

/-- The composition comparison retains the actual coefficient map. -/
@[reassoc]
lemma coinductionCompIso_naturality {A B : Rep.{u} k G} (φ : A ⟶ B) :
    (coindFunctor k g).map ((coindFunctor k f).map φ) ≫
        (coinductionCompIso (k := k) f g).hom.app B =
      (coinductionCompIso (k := k) f g).hom.app A ≫ (coindFunctor k (g.comp f)).map φ :=
  (coinductionCompIso (k := k) f g).hom.naturality φ

end Rep
