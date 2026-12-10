/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.UnivalentClassSSharedDefs

namespace MathlibExt.Analysis.UnivalentClassSShared

/-- The definition unfolds to its four conditions. -/
example (f : ℂ → ℂ) :
    IsNormalizedUnivalent f ↔
      (DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧
        f 0 = 0 ∧ deriv f 0 = 1) := by
  rfl

/-- The identity is in the class `S`. -/
example : IsNormalizedUnivalent id := by
  simp [IsNormalizedUnivalent, differentiableOn_id, Set.injOn_id]

/-- A nonzero constant fails the normalization `f 0 = 0`. -/
example : ¬ IsNormalizedUnivalent (fun _ => 1) := by
  simp [IsNormalizedUnivalent]

/-- The zero function fails the normalization `f' 0 = 1`. -/
example : ¬ IsNormalizedUnivalent (fun _ => 0) := by
  simp [IsNormalizedUnivalent]

/-- A translation fails the normalization `f 0 = 0`. -/
example : ¬ IsNormalizedUnivalent (fun z => z + 1) := by
  simp [IsNormalizedUnivalent]

end MathlibExt.Analysis.UnivalentClassSShared
