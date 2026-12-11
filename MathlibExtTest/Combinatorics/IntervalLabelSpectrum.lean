/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntervalLabelSpectrum
import Mathlib.Tactic

open MathlibExt.Combinatorics.IntervalLabelSpectrum

-- An alternating five-edge path has five changes. A constant path has none.
example : changes (fun i : Fin 6 => decide (i.val % 2=1)) = Finset.range 5 := by decide
example : changes (fun _ : Fin 1 => false) = ∅ := by decide
