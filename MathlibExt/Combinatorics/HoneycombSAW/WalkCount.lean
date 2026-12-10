/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombWalkCount
public import MathlibExt.Combinatorics.HoneycombSAW.Walks

/-!
# Direction words and vertex lists count the same walks

A self-avoiding direction word determines the list of its visited vertices, and this is a
bijection onto the self-avoiding vertex lists from the origin.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

theorem walkCount_eq_sawCount (n : ℕ) : walkCount n = sawCount n := by
  sorry

end Combinatorics.HoneycombSAW
