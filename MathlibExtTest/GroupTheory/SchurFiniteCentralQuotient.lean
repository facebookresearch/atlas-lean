/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchurFiniteCentralQuotient

/-!
# Tests for Schur's theorem on finite central quotients

In a commutative group the center is everything, so the commutator subgroup is finite; so it is
in any group with finitely many elements.
-/

namespace MathlibExtTest.GroupTheory.SchurFiniteCentralQuotient

open MetaMathlibExt

example (G : Type*) [CommGroup G] : Finite (commutator G) :=
  finite_commutator_of_finiteIndex_center (by rw [CommGroup.center_eq_top]; infer_instance)

example (G : Type*) [Group G] [Finite G] : Finite (commutator G) :=
  finite_commutator_of_finiteIndex_center inferInstance

end MathlibExtTest.GroupTheory.SchurFiniteCentralQuotient
