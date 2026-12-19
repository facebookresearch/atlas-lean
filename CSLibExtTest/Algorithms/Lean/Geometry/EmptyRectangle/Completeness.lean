/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Completeness
import Mathlib.Tactic.NormNum

/-! Rational supports need not coincide with a competitor’s own endpoints. -/

namespace AxisRectangle.TestsCompleteness
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

example {B P R} (ok : Feasible B P R) (a : R.1.1 < R.1.2) (b : R.2.1 < R.2.2) :
    ∃ T : Frame ℚ, Encloses (lift T) R ∧ area R ≤ area (lift T) := by
  obtain ⟨_,_,_,_,_,T,_,inc⟩ := strip_complete ok a b
  exact ⟨T,inc,area_mono ok.1 inc⟩

end AxisRectangle.TestsCompleteness
