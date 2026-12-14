/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

/-!
# A point of every scalar-category frame

For a commutative ring `k` and a DG frame `R` of the opposite of the scalar category of `k`, the
augmentation of `R` in simplicial degree zero is a quasi-equivalence, so it is essentially
surjective up to homotopy. As the scalar category has an object, the degree-zero category of `R`
is nonempty, and `classical_scalar_frame_point` chooses one of its objects. Every object of the
degree-zero category lies over the unique object of the scalar category.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

universe u

/-- Choose an actual point of the scalar-category Reedy frame. -/
def classical_scalar_frame_point (k : Type u) [CommRing k]
    (R : DGFrame k (oppositeCategory (scalarCategory k))) : ScalarFramePoint R :=
  ⟨Classical.choose ((R.augmentation_weak ⦋0⦌).essentiallySurjective (op PUnit.unit))⟩
