/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.AnnouncementSupportDoubling
import Mathlib.Tactic

open MathlibExt.GameTheory.AnnouncementSupportDoubling

example : ∀ S ⊆ Finset.range 2, S.Nonempty → supports 2 (fun i => 3 ^ i) S := by
  apply (allSupports ..).2
  · intro i hi; have : i=0 := by omega
    subst i; norm_num
  · intro i _; positivity
