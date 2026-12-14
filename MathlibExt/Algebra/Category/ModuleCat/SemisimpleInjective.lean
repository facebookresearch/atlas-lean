/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Categorical injectivity over semisimple rings

The native module-theoretic injectivity theorem supplies the corresponding
categorical injective object for every module over a semisimple ring.
-/

@[expose] public section

universe u v

namespace ModuleCat

variable {R : Type u} [Ring R] [IsSemisimpleRing R]

/-- Every module over a semisimple ring is a categorical injective object. -/
instance injective_of_isSemisimpleRing (M : ModuleCat.{v} R) :
    CategoryTheory.Injective M := by
  letI : Module.Injective R M := Module.injective_of_isSemisimpleRing R M
  exact Module.injective_object_of_injective_module (R := R) (M := M)

end ModuleCat
