/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.DeterministicDisjointness

open MathlibExt.Computability.CommunicationComplexity

-- Positive-width disjointness is not constant even at the smallest positive width.
example : commComplexity (fun x y => !(disjFn 1 x y)) = 2 :=
  commComplexity_disjointness (by decide)

-- At zero width every pair is disjoint and a single true leaf suffices.
example : commComplexity (fun x y => !(disjFn 0 x y)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply commComplexity_le_depth (p := Protocol.output true)
  intro x y
  simp [Protocol.eval, disjFn]
