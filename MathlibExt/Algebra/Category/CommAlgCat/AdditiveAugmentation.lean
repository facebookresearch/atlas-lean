/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModuleAsphericityBoundaryRLP
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Additive augmentation conditions for simplicial commutative algebras

For a commutative ring k and a fixed k-algebra A, an algebra diagram Q over
the constant diagram on A determines an augmented simplicial k-module by
the two native forgetful functors. Its additive resolution condition is
that the canonical normalized augmentation is a quasi-isomorphism.

The actual algebra diagram and augmentation are retained. Ground-ring and
algebra-carrier universes stay independent, with carrier height max u v.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u v

namespace CommAlgCat

variable (k : Type u) [CommRing k] (A : CommAlgCat.{max u v} k)

/--
The augmented simplicial algebra with diagram `Q.left`, target `A`, and augmentation
`Q.hom`, for `Q` in the over category of the constant diagram on `A`.
-/
def augmentedAlgebraOfOver
    (Q : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) :
    SimplicialObject.Augmented (CommAlgCat.{max u v} k) where
  left := Q.left
  right := A
  hom := Q.hom

/--
The augmented simplicial `k`-module obtained from `Q → const A` by forgetting the
algebra structure in every degree and on the augmentation.
-/
def additiveAugmentedResolution
    (Q : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) :
    SimplicialObject.Augmented (ModuleCat.{max u v} k) :=
  ((SimplicialObject.Augmented.whiskering (CommAlgCat.{max u v} k)
    (ModuleCat.{max u v} k)).obj (forget₂ (CommAlgCat.{max u v} k) (AlgCat.{max u v} k) ⋙
      forget₂ (AlgCat.{max u v} k) (ModuleCat.{max u v} k))).obj (augmentedAlgebraOfOver k A Q)

/--
The additive asphericity condition on `Q → const A`: the induced normalized module
augmentation is a quasi-isomorphism.
-/
def additiveResolutionCondition
    (Q : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) : Prop :=
  QuasiIso (AlgebraicTopology.NormalizedAugmentation.augmentation
    (additiveAugmentedResolution k A Q))

end CommAlgCat

end
