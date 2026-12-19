/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.KrawtchoukHermiteLimit
import Mathlib.Tactic.NormNum

open MathlibExt.InformationTheory Finset
open scoped BigOperators

open Polynomial Real Filter Topology in
/-- At `j = 3` and `z = 1/2` the limit is `H₃(1/2)/√(3!) = (-11/8)/√6`. -/
example : Tendsto (fun n : ℕ =>
      aeval (((n:ℝ)-(1/2)*sqrt n)/2) (binaryKrawtchouk n 3) / sqrt (n.choose 3))
    atTop (𝓝 ((-11/8) / sqrt 6)) := by
  have h3 : aeval (1/2 : ℝ) (hermite 3) = -11/8 := by
    simp [hermite_succ, derivative_mul]; norm_num
  have t := krawtchouk_hermite_limit 3 (1/2)
  rwa [h3, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at t

open Polynomial Real in
/-- In degree zero the normalized mode is `1` for every `n`. -/
example (z : ℝ) (n : ℕ) :
    aeval (((n:ℝ)-z*sqrt n)/2) (binaryKrawtchouk n 0) / sqrt (n.choose 0) = 1 := by
  simp [binaryKrawtchouk_zero]

open Polynomial Real in
/-- The degree-zero case at `n = 0`. -/
example (z : ℝ) :
    aeval ((((0:ℕ):ℝ)-z*sqrt (0:ℕ))/2) (binaryKrawtchouk 0 0) / sqrt ((0:ℕ).choose 0) = 1 := by
  simp [binaryKrawtchouk_zero]

open Polynomial Real in
/-- In degree one the normalized mode is `z` as soon as `n > 0`. -/
example (z : ℝ) (n : ℕ) (hn : 0 < n) :
    aeval (((n:ℝ)-z*sqrt n)/2) (binaryKrawtchouk n 1) / sqrt (n.choose 1) = z := by
  have sp : 0 < sqrt (n:ℝ) := sqrt_pos.mpr (by exact_mod_cast hn)
  simp [binaryKrawtchouk_one, map_ofNat]
  field_simp
  exact sub_sub_cancel _ _
