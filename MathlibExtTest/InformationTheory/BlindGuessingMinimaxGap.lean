/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BlindGuessingMinimaxGap

open InformationTheory Finset
open scoped ENNReal

-- Under a geometric or any other prior, the infimum average loss is zero.
example (p : PMF ℕ) : (⨅ d : PMF ℕ, ∑' t, p t * ∑ k ∈ range t, d k) = 0 :=
  blind_guessing_minimax_gap.2.1 p
