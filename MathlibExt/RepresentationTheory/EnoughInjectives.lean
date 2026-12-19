/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Enough injectives for representation categories

The native representation/module-monoid-algebra equivalence transports the
native enough-injective module-category instance. The coefficient algebra is
required to be small in the selected representation-carrier universe; no
cohomology or replacement model is assumed.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Monoid G]

instance enoughInjectivesOfSmallMonoidAlgebra [Small.{uv} (MonoidAlgebra k G)] :
    EnoughInjectives (Rep.{uv} k G) := by
  let : EnoughInjectives (ModuleCat.{uv} (MonoidAlgebra k G)) := inferInstance
  exact EnoughInjectives.of_equivalence (toModuleMonoidAlgebra (k := k) (G := G))

end Rep
