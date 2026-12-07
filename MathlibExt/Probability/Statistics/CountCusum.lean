/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Count CUSUM and EWMA statistics

The count CUSUM and the exponentially weighted moving average of a sequence of counts, on the
coordinate space `ℕ → ℕ` (coordinate `i` is the observation `y_{i+1}`), beside Page's
likelihood-ratio CUSUM `MeasureTheory.pageCusum`.
-/

@[expose] public section

namespace MeasureTheory

/-- The count CUSUM with reference value `k`: `C 0 = 0` and
`C (n + 1) = max 0 (C n + y n - k)`. Coordinate `y n` is the source observation `y_{n+1}`, so
the statistic at time `n` uses the first `n` observations. -/
noncomputable def countCusum (k : ℝ) : ℕ → (ℕ → ℕ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun y => max 0 (countCusum k n y + (y n : ℝ) - k)

/-- The EWMA statistic with forgetting factor `γ`: `z 0 = 0` and
`z (n + 1) = γ * y n + (1 - γ) * z n`. Coordinate `y n` is the source observation
`y_{n+1}`. -/
noncomputable def ewma (γ : ℝ) : ℕ → (ℕ → ℕ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun y => γ * (y n : ℝ) + (1 - γ) * ewma γ n y

end MeasureTheory
