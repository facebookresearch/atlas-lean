/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairedRunwayQuotes
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedRunwayQuotes

example : bill (fun _ => 12) (fun _ => 2) 2 3=9 := by norm_num [bill, Finset.sum_range_succ]
