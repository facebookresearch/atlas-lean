/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.SokhotskiPlemeljBoundaryValues

open MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

-- The boundary distributions are tempered distributions on `ℝ` with complex values.
noncomputable example : TemperedDistribution ℝ ℂ × TemperedDistribution ℝ ℂ :=
  (uPlus, uMinus)

-- The principal-value pairing is a complex number for each complex-valued Schwartz function.
noncomputable example (φ : SchwartzMap ℝ ℂ) : ℂ :=
  principalValuePairing φ
