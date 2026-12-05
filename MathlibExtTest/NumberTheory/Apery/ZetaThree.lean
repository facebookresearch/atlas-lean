/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Apery.ZetaThree
import MathlibExt.NumberTheory.Apery.Approximation
import MathlibExt.NumberTheory.LcmInterval.ExponentialBound

open Filter Topology

example : Irrational ((riemannZeta (3 : ℂ)).re) := irrational_zeta_three

example : Tendsto (fun n => Apery.b n / Apery.a n) atTop (𝓝 (riemannZeta (3 : ℂ)).re) :=
  Apery.tendsto_b_div_a

example : ∃ C : ℝ, ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C * 3 ^ n :=
  Nat.lcmUpto_le_mul_pow_three

example {C : ℝ} (hC : ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C * 3 ^ n) : 1 ≤ C := by
  simpa [Nat.lcmUpto] using hC 0
