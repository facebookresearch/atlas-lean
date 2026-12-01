/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Field.Rat
public import WantedExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Counted voters, exact quota arithmetic, and JSON file output
-/

public section

namespace MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted

/-- Expanding the counted ballots gives exactly the source sum of counts. -/
theorem voterCount_eq_sum (e : Election) :
    e.voterCount = (e.ballots.map Ballot.count).sum := by
  simp [Election.voterCount, Election.expandedBallots, List.length_flatMap]

/-- Positive source denominators make the rational quota exactly the integer cross product. -/
theorem quota_iff_cross_multiplication (k n t s : Nat) (hk : 0 < k) (hn : 0 < n) :
    (t : ℚ) / k ≤ (s : ℚ) / n ↔ t * n ≤ s * k := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn)]
  norm_cast

/-- Write the election JSON to the caller's path and return that path for submission. -/
def writeSubmission (e : Election) (path : System.FilePath) : IO System.FilePath := do
  IO.FS.writeFile path e.submissionJson.compress
  pure path

end MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted
