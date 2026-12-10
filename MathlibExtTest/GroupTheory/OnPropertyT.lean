/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OnPropertyT

/-! Tests for the property (T) definitions: the Laplacian of the empty set is zero, and the
group-ring involution fixes the identity element. -/

namespace MathlibExtTest.GroupTheory.OnPropertyT

open MathlibExt.GroupTheory.OnPropertyTWanted

example {G : Type} [Group G] : OnPropertyT.Laplacian (∅ : Finset G) = 0 := by
  simp [OnPropertyT.Laplacian]

example {G : Type} [Group G] :
    OnPropertyT.groupRingInvolution (1 : MonoidAlgebra ℝ G) = 1 := by
  simp [OnPropertyT.groupRingInvolution, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]

end MathlibExtTest.GroupTheory.OnPropertyT
