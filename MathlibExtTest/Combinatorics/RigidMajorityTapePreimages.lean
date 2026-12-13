/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RigidMajorityTapePreimages
import Mathlib.Tactic

/-! # Local obstructions to unique majority ancestry

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance between finite words. The ancestry criterion for a three-site smoother on an integer-indexed tape is local. -/

namespace RigidMajorityTapePreimagesTest
open MathlibExt.Combinatorics.RigidMajorityTapePreimages

example : ∃ x, x ≠ (fun _ : ℤ ↦ false) ∧ smooth x = fun _ ↦ false := by
  apply (ambiguity _ (by funext i; simp [smooth])).2
  exact ⟨0,Or.inl (fun _ _ _ ↦ rfl)⟩

end RigidMajorityTapePreimagesTest
