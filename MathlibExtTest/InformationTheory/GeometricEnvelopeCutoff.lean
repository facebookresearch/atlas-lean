/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricEnvelopeCutoff
import Mathlib.Tactic

open Finset Set InformationTheory

-- With success probability constrained to at least 1/3, lengths zero and one
-- form the unclipped prefix; the total geometric envelope is 61/36.
example : let G := fun n : ℕ => let p := max (1/3:ℝ) (1/((n:ℝ)+1)); p*(1-p)^n
    HasSum G (61/36) := by
  intro G
  have cert := geometric_envelope_cutoff (1/3) (by constructor <;> norm_num)
  have h := cert.2.1 2 (by norm_num)
  convert h using 1; norm_num [sum_range_succ]
