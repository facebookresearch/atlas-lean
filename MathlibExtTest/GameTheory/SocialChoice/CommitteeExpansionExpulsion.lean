/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CommitteeExpansionExpulsion
import Mathlib.Tactic

open MathlibExt.GameTheory.CommitteeExpansionExpulsion

example : score (1 / 2) 3 2 (fun i => decide (i≠0))=10 := by norm_num [score]
