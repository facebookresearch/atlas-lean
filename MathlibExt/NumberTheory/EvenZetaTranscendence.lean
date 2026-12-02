/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
import MathlibExt.NumberTheory.PiTranscendence

/-!
# Transcendence of the even zeta values

Euler's evaluation expresses the real zeta series at a positive even integer as a rational
multiple of a positive power of π. Positivity of the series ensures the multiplier is nonzero.
-/

namespace Real

/-- For each integer $m \ge 1$, the real value $\zeta(2m)$ is transcendental over $\mathbb Q$.
The series is indexed from zero, whose term is zero by totalized division.

Source: S. Fischler, J. Sprang and W. Zudilin, *Many odd zeta values are irrational*,
Compositio Mathematica 155 (2019), introduction. -/
public theorem transcendental_zeta_even {m : ℕ} (hm : m ≠ 0) :
    Transcendental ℚ (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) := by
  let c : ℚ := (-1) ^ (m + 1) * 2 ^ (2 * m - 1) * bernoulli (2 * m) / (2 * m).factorial
  have heval : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) = c • π ^ (2 * m) := by
    rw [(hasSum_zeta_nat hm).tsum_eq, Algebra.smul_def]
    change _ = (c : ℝ) * π ^ (2 * m)
    dsimp [c]
    push_cast
    ring
  have hpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) :=
    (hasSum_zeta_nat hm).summable.tsum_pos (fun n => by positivity) 1 (by simp)
  have hc : c ≠ 0 := by
    intro h
    rw [heval, h, zero_smul] at hpos
    exact (lt_irrefl _ hpos)
  rw [heval]
  intro h
  exact transcendental_pi <| IsAlgebraic.of_pow (by omega : 0 < 2 * m) <|
    IsAlgebraic.of_smul (mem_nonZeroDivisors_iff_ne_zero.mpr hc) h

end Real
