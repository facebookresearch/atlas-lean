/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CorruptLinearReadoutLists
import Mathlib.Tactic

/-! # Lists of scalar readouts with corrupted probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.3, pp. 133–134; §7.5, Definition 7.37, p. 243. Vadhan defines Hamming list decoding and local correction. The fixed linear-probe list under adversarial substitutions is proved here. -/

open MathlibExt.InformationTheory.CorruptLinearReadoutLists
namespace CorruptLinearReadoutListsTest
-- An identity observation outside an empty mask fixes the only coordinate.
example (v r : Unit → ℚ) : v ∈ fiber (LinearMap.id : (Unit → ℚ) →ₗ[ℚ] (Unit → ℚ)) r ∅ ↔ v=r := by
  simp [fiber,funext_iff]
end CorruptLinearReadoutListsTest
