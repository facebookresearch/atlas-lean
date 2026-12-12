/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TriangleBallotCounts
import Mathlib.Tactic

open MathlibExt.GameTheory.TriangleBallotCounts

example : Profile 3 2 2 2 := (counts_iff ..).2 (by decide)
example : ¬Profile 4 3 3 3 := by rw [counts_iff]; decide
