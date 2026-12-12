/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionedEventInformation
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X : Type} [Fintype X]
    (law : {P : X → Bool → ℝ // (∀ x b, 0 ≤ P x b) ∧ (∑ x, (P x true+P x false)) = 1})
    (half : (∑ x, law.val x true) = 1/2) :=
  conditioned_event_information law (by rw [half]; norm_num)
