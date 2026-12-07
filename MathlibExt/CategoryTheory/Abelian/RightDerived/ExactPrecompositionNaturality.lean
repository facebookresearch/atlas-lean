/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Exact-precomposition comparison coordinates

The resolution comparison has the coordinates of the canonical natural
precomposition isomorphism. The retained comparison names use that
isomorphism and its naturality.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (U : A ⥤ B) (V : B ⥤ C) [U.Additive] [V.Additive]
  [U.PreservesHomology] [U.PreservesInjectiveObjects]

private lemma exactPrecompositionCoordinate_eq_canonical (X : A) (n : ℕ) :
    rightDerivedCompIsoOfPreservesInjectiveObjects U V X n =
      (rightDerivedPrecompIso U V n).app X := by
  rw [rightDerivedPrecompIso_app_eq U V n (injectiveResolution X)]
  rfl

/-- The resolution comparison preserves every coefficient map. -/
@[reassoc]
lemma rightDerivedCompIsoOfPreservesInjectiveObjects_naturality
    {X Y : A} (f : X ⟶ Y) (n : ℕ) :
    ((U ⋙ V).rightDerived n).map f ≫
        (rightDerivedCompIsoOfPreservesInjectiveObjects U V Y n).hom =
      (rightDerivedCompIsoOfPreservesInjectiveObjects U V X n).hom ≫
        (V.rightDerived n).map (U.map f) := by
  rw [exactPrecompositionCoordinate_eq_canonical, exactPrecompositionCoordinate_eq_canonical]
  exact (rightDerivedPrecompIso U V n).hom.naturality f

/-- Exact precomposition uses the canonical natural derived comparison. -/
abbrev rightDerivedCompNatIsoOfPreservesInjectiveObjects (n : ℕ) :
    (U ⋙ V).rightDerived n ≅ U ⋙ V.rightDerived n :=
  rightDerivedPrecompIso U V n

@[simp]
lemma rightDerivedCompNatIsoOfPreservesInjectiveObjects_app (X : A) (n : ℕ) :
    (rightDerivedCompNatIsoOfPreservesInjectiveObjects U V n).app X =
      rightDerivedCompIsoOfPreservesInjectiveObjects U V X n :=
  (exactPrecompositionCoordinate_eq_canonical U V X n).symm

end CategoryTheory.Functor
