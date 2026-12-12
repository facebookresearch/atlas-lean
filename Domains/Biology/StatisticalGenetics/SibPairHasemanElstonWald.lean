/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.SibPairHasemanElstonWanted

/-- The noncentrality parameter of the normal Wald reference: squared effect divided by
its working sampling variance. -/
noncomputable def waldNoncentrality (effect samplingVariance : ℝ) : ℝ :=
  effect ^ 2 / samplingVariance

end WantedExt.Biology.SibPairHasemanElstonWanted
