/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorRevealingConvergentsOfSqrt2041

import Mathlib

example : (GenContFract.of (Real.sqrt 2041)).s.get? 35 = some ⟨1, 90⟩ := by
  obtain ⟨_, _, h⟩ := MetaMathlibExt.factor_revealing_convergents_of_sqrt_2041
  exact h.2.1 35
