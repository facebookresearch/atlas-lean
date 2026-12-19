/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranscriptKraftDeficit
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol Real
example {X Y : Type} (P : Protocol X Y) (p : P.leaves → ℝ) (h : ∀ t, 0 ≤ p t)
    (norm : ∑ t, p t = 1) := (transcript_kraft_deficit P p h norm).2.2.2
