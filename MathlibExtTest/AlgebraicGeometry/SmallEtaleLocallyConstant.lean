/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant

/-!
# Tests for the constant sheaf on the small étale site
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmallEtaleLocallyConstant

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- The sections of the sheaf of locally constant functions over `U` are the locally constant
functions on `U`. -/
example (X : Scheme.{u}) (M : Type u) (U : X.Etale) :
    (Scheme.Etale.locallyConstantSheaf X M).obj.obj (Opposite.op U) = LocallyConstant U.left M :=
  rfl

/-- They are the morphisms over `X` into the constant `X`-scheme on `M`. -/
noncomputable example (X : Scheme.{u}) (M : Type u) :
    Scheme.Etale.locallyConstantPresheaf X M ≅
      (Scheme.Etale.forget X).op ⋙ yoneda.obj (Scheme.constant X M) :=
  Scheme.Etale.locallyConstantPresheafIso X M

/-- The constant sheaf on `M` is the sheaf of locally constant functions. -/
noncomputable example (X : Scheme.{u}) (M : Type u) :
    (constantSheaf X.smallEtaleTopology (Type u)).obj M ≅
      Scheme.Etale.locallyConstantSheaf X M :=
  Scheme.Etale.constantSheafIsoLocallyConstant X M

/-- The same holds for sheaves of modules; for `X : Scheme.{0}` and `R = ULift ℤ` this is main's
étale coefficient category. -/
noncomputable example (X : Scheme.{0}) (M : Type) [AddCommGroup M] :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ))).obj
        (ModuleCat.of (ULift.{1} ℤ) (ULift.{1} M)) ≅
      Scheme.Etale.locallyConstantModuleSheaf X (ULift.{1} ℤ) M :=
  Scheme.Etale.constantSheafIsoLocallyConstantModule X (ULift.{1} ℤ) M

end MathlibExtTest.AlgebraicGeometry.SmallEtaleLocallyConstant
