/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimalNormal

/-!
# Tests for minimal normal subgroups

* The trivial subgroup is not minimal normal.
-/

namespace MinimalNormalTest

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

example {Q : Type} [Group Q] : ¬ IsMinimalNormal (⊥ : Subgroup Q) :=
  fun h => h.2.1 rfl

end MinimalNormalTest
