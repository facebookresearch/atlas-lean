/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.UnequalLabelMediation
import Mathlib.Tactic

open MathlibExt.GameTheory.UnequalLabelMediation

example (a b : Fin 3 → ℝ) (h : device (fun _ => 1 / 3) a b 1) : a 0 + b 0=1 / 3 := (h 0).2.2.1
