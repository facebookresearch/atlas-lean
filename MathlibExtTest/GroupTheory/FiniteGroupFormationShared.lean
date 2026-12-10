/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.FiniteGroupFormationShared

/-! # Local formations and residuals of finite groups -/

namespace MathlibExtTest.FiniteGroupFormationShared

open MathlibExt.GroupTheory.FiniteGroupFormationShared
open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted

/-- A local formation contains the trivial group. -/
example (𝔉 : FiniteGroupClass) (h : IsLocalFormation 𝔉) : 𝔉 Unit :=
  h.2.1

/-- The residual with respect to the class of all finite groups is trivial. -/
example (G : Type) [Group G] [Finite G] : residual (fun _ _ _ => True) G = ⊥ :=
  le_antisymm (iInf_le_of_le ⊥ (iInf_le_of_le inferInstance (iInf_le_of_le trivial le_rfl)))
    bot_le

/-- The residual with respect to the empty class is the whole group. -/
example (G : Type) [Group G] [Finite G] : residual (fun _ _ _ => False) G = ⊤ :=
  eq_top_iff.mpr (le_iInf fun _ => le_iInf fun _ => le_iInf fun h => h.elim)

end MathlibExtTest.FiniteGroupFormationShared
