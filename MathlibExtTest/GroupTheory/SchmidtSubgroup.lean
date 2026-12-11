/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchmidtSubgroup

/-! # Tests for `MathlibExt.GroupTheory.SchmidtSubgroup` -/

namespace MathlibExtTest.GroupTheory.SchmidtSubgroup

open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

/-- A Schmidt subgroup is not nilpotent. -/
example {G : Type} [Group G] (H : Subgroup G) (h : IsSchmidtSubgroup H) : ¬ Group.IsNilpotent H :=
  h.1

/-- Every proper subgroup of a Schmidt subgroup is nilpotent. -/
example {G : Type} [Group G] (H K : Subgroup G) (h : IsSchmidtSubgroup H) (hK : K < H) :
    Group.IsNilpotent K := h.2 K hK

end MathlibExtTest.GroupTheory.SchmidtSubgroup
