/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BipartiteTwoSecretExclusions
import Mathlib.Tactic

/-! # Bipartite exclusion graphs of two-secret transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, two-secret questions, pp. 162–163. Vadhan asks for a list intersecting an unknown secret pair. The shortest fixed transcript realizing a named incompatibility graph is characterized here. -/

namespace BipartiteTwoSecretExclusionsTest
open MathlibExt.Combinatorics.BipartiteTwoSecretExclusions
example : realizes (fun a b : Bool ↦ a=true ∧ b=false)
    (fun (_ : Unit) a ↦ a=true) (fun _ b ↦ b=false) := by
  refine ⟨fun _ _ _ x y ↦ x.trans y.symm,fun _ _ _ x y ↦ x.trans y.symm,?_⟩
  intro a b; simp
end BipartiteTwoSecretExclusionsTest
