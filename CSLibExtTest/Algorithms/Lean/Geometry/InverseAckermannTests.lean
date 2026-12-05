/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann
public meta import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

-- The source's first row rounds up and does not use the higher rows' stopping convention.
example : inverseAckermannLevel 0 0 = 0 := by rw [inverseAckermannLevel_zero]
example : inverseAckermannLevel 0 1 = 1 := by rw [inverseAckermannLevel_zero]
example : inverseAckermannLevel 0 5 = 3 := by rw [inverseAckermannLevel_zero]
example (k : ℕ) : inverseAckermannLevel (k + 1) 0 = 0 := by simp
example (k : ℕ) : inverseAckermannLevel (k + 1) 1 = 0 := by simp

-- The second row is a ceiling logarithm, not the floor logarithm.
example : inverseAckermannLevel 1 8 = 3 := by rw [inverseAckermannLevel_one]; decide
example : inverseAckermannLevel 1 9 = 4 := by rw [inverseAckermannLevel_one]; decide

-- At 17 the third row reaches 1 after 17 ↦ 5 ↦ 3 ↦ 2 ↦ 1, not after three applications.
example : ((Nat.clog 2)^[3]) 17 = 2 := by decide
example : ((Nat.clog 2)^[4]) 17 = 1 := by decide

-- Exercise the executable search at both ends of several row-number transitions.
#guard inverseAckermann 0 == 1
#guard inverseAckermann 1 == 1
#guard inverseAckermann 6 == 1
#guard inverseAckermann 7 == 2
#guard inverseAckermann 8 == 2
#guard inverseAckermann 9 == 3
#guard inverseAckermann 16 == 3
#guard inverseAckermann 17 == 4
#guard inverseAckermann 65536 == 4
#guard inverseAckermann 65537 == 5

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
