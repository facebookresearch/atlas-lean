/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwappedExponentialSelectiveRisk
import Mathlib.Tactic

open Real InformationTheory

-- A three-to-one rate contrast and rejection price one quarter require a lead
-- exceeding half the log of three for strict savings over abstention at that lead.
example (d : ℝ) : exp (-3*d)/(exp (-3*d)+exp (-1*d))<1/4 ↔ log 3/2<d := by
  have h := (swapped_exponential_selective_risk 3 1 (1/4) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).2.1 d
  convert h using 1; norm_num
