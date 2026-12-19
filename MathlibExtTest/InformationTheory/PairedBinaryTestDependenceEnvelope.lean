/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedBinaryTestDependenceEnvelope
import Mathlib.Tactic

open InformationTheory

-- Two given pairs of marginals have no extra joint advantage precisely for
-- joint-success differences from 1/6 to 1/4, including both endpoints.
example (t : ℝ) : (|t|+|1/4-t|+|1/6-t|+|t-(1/4+1/6)|)/2=1/4 ↔
    t∈Set.Icc (1/6:ℝ) (1/4) := by
  have h := ((paired_binary_test_dependence_envelope (3/4) (2/3) (1/2) (1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).2.2.1 t).2
  convert h using 1 <;> norm_num
