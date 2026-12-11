/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuotaPivotAverage
import Mathlib.Tactic

open MathlibExt.GameTheory.QuotaPivotAverage

example : ((Finset.range 10).filter (fun t => Pivots 4 3 t)) = {4, 5, 6} := by decide
example : ¬ Pivots 4 0 4 := by decide
