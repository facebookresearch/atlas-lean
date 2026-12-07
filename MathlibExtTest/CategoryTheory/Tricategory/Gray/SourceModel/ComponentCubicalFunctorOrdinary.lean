/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalFunctor

/-!
# Source-order cubical composition from ordinary imports

The complete cubical laws, reversed source factors, tensorator Iso, and normal
composition are checked on the original component data.
-/

open CategoryTheory CategoryTheory.Bicategory

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

example (a b c : T) : Gray.IsCubical (GrayCategory.sourceCubicalData a b c) :=
  GrayCategory.sourceCubicalData_isCubical a b c

example (a b c : T) :
    Gray.CubicalFunctor (A := b ⟶ c) (B := a ⟶ b) (C := a ⟶ c)
      (fun q p => p ≫ q) :=
  GrayCategory.sourceCubicalFunctor a b c

example (a b c : T) :
    (GrayCategory.sourceCubicalFunctor a b c).toCubicalData =
      GrayCategory.sourceCubicalData a b c := rfl

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    (GrayCategory.sourceCubicalFunctor a b c).toCubicalData.γ theta eta =
      GrayCategory.tensorator eta theta :=
  GrayCategory.sourceCubicalData_tensorator eta theta

example (a b c : T) :
    Gray.NormalCubicalPseudofunctor (b ⟶ c) (a ⟶ b) (a ⟶ c) :=
  GrayCategory.sourceNormalComposition a b c

example (a b c : T) :
    (GrayCategory.sourceNormalComposition a b c).toStrictlyUnitaryPseudofunctor.toPseudofunctor =
      (GrayCategory.sourceCubicalFunctor a b c).toPseudofunctor :=
  (GrayCategory.sourceCubicalFunctor a b c).toNormalPseudofunctor_toPseudofunctor

example {a b c : T} (q : b ⟶ c) (p : a ⟶ b) :
    (GrayCategory.sourceNormalComposition a b c).toStrictlyUnitaryPseudofunctor.toPseudofunctor.obj
        (q, p) = p ≫ q := rfl
