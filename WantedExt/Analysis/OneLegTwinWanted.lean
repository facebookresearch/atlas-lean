/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.LinearMultistep
public import MathlibExt.Analysis.OneLegTwin

/-!
# One-leg twin of a linear multistep method
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

/-- For admissible coefficients of a linear `k`-step method (`0 < k`, `α k ≠ 0`, and `α 0 ≠ 0`
or `β 0 ≠ 0`), with `σ` the method's second characteristic polynomial, `IsOneLegStep` holds
exactly when `∑ j, α j * y (n + j) = h * σ(1) * f ((∑ j, β j * y (n + j)) / σ(1))`. -/
theorem isOneLegStep_iff (k : ℕ) (hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    IsOneLegStep k α β f h y n ↔
      (∑ j, α j * y (n + j.val)) =
        h * (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 *
          f ((∑ j, β j * y (n + j.val)) /
            (linearMultistepMethod k hk α β hα h₀).sigma.eval 1) := by
  rw [LinearMultistepData.sigma_eval_one]
  rfl

end MathlibExt.Analysis.Numerical
