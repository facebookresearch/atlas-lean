/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RenewalHassle
import Mathlib.Tactic

open MathlibExt.GameTheory.RenewalHassle

example (d : ℝ) (hd : d ∈ Set.Ioo 0 1) : ∃ r : ℝ, 0 ≤ r ∧ r=2 + d * pay r := by
  obtain ⟨r, nr, h, _⟩ := (churn d hd).2 2 (by norm_num); exact ⟨r, nr, h⟩
