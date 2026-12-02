/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PerfectCoverPrescribedOddCoordinates

open MetaMathlibExt MetaMathlibExt.PerfectSubsetSumCover

-- The subset sums of {1, 2} are 0, 1, 2, and 3. It includes elements of orders four and two.
example : ∃ S : Finset (ZMod 4), IsPerfectCover S ∧ (1 : ZMod 4) ∈ S ∧ (2 : ZMod 4) ∈ S :=
  ⟨{1, 2}, isPerfectCover_zmod_four.1, by decide, by decide⟩

-- The existence assertion also applies to the trivial group.
example : ∃ S : Finset (ZMod 1), IsPerfectCover S :=
  (exists_isPerfectCover_mem (n := 0) (ZMod.card 1)).1

-- In the order-four cyclic group, prescribing 3 requires lifting the nonzero quotient class.
example : ∃ S : Finset (ZMod 4), IsPerfectCover S ∧ (3 : ZMod 4) ∈ S :=
  (exists_isPerfectCover_mem (n := 2) (ZMod.card 4)).2 3 (by decide)

-- The nonzero element 2 lies in the kernel of the quotient by {0, 2}.
example : ∃ S : Finset (ZMod 4), IsPerfectCover S ∧ (2 : ZMod 4) ∈ S :=
  (exists_isPerfectCover_mem (n := 2) (ZMod.card 4)).2 2 (by decide)
