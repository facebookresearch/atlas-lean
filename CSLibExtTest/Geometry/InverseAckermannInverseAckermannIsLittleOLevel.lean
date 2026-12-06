/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Geometry.InverseAckermannInverseAckermannIsLittleOLevel
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Tests for growth of the inverse Ackermann hierarchy

Every natural multiple of the inverse Ackermann function is eventually bounded by ceiling
division by two, the base-two ceiling logarithm, and any iteration count at which repeated
base-two ceiling logarithms reach at most one.

These are corollaries of the growth comparisons in *Computational Geometry*, ETH Zürich lecture
notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

open Filter
open Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

namespace CSLibExtTest.Geometry.InverseAckermannInverseAckermannIsLittleOLevel

example (m : ℕ) : ∀ᶠ n : ℕ in atTop, m * inverseAckermann n ≤ (n + 1) / 2 := by
  have h := Asymptotics.isLittleO_iff_nat_mul_le.1 (inverseAckermann_isLittleO_level 0) m
  simpa only [inverseAckermannLevel_zero, Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le]
    using h

example (m : ℕ) : ∀ᶠ n : ℕ in atTop, m * inverseAckermann n ≤ Nat.clog 2 n := by
  have h := Asymptotics.isLittleO_iff_nat_mul_le.1 (inverseAckermann_isLittleO_level 1) m
  simpa only [inverseAckermannLevel_one, Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le]
    using h

example (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, ((Nat.clog 2)^[j]) n ≤ 1 → m * inverseAckermann n ≤ j := by
  have h := Asymptotics.isLittleO_iff_nat_mul_le.1 (inverseAckermann_isLittleO_level 2) m
  have hn : ∀ᶠ n : ℕ in atTop, m * inverseAckermann n ≤ inverseAckermannLevel 2 n := by
    simpa only [Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le] using h
  exact hn.mono fun n h j hj => h.trans ((inverseAckermannLevel_two_isLeast n).2 hj)

end CSLibExtTest.Geometry.InverseAckermannInverseAckermannIsLittleOLevel
