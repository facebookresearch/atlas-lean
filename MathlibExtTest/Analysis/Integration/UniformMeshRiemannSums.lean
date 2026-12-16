/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Integration.UniformMeshRiemannSums
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for Riemann sums on a uniform mesh

* The exponential is monotone, so its left and right Riemann sums with step `h > 0` bracket its
  integral over `[0, k h]` and differ from it by at most `h (exp (k h) - 1)`.
* `x ↦ -x` is antitone, with the reverse bracket.
* The average of the exponential over `[0, x]` increases with `x`, and that of `t ↦ exp (-t)`
  decreases.
* For `f x = x` on `[0, 1]`, `∑_{i<M} (i + 1)/M - M ∫₀¹ x dx = (M + 1)/2 - M/2 → 1/2`.
-/

namespace MathlibExtTest.Analysis.Integration.UniformMeshRiemannSums

open Finset Filter Topology MathlibExt.Analysis.Integration

example (k : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range k, Real.exp (0 + i * h)) * h ≤ ∫ x in (0 : ℝ)..0 + k * h, Real.exp x ∧
      ∫ x in (0 : ℝ)..0 + k * h, Real.exp x ≤ (∑ i ∈ range k, Real.exp (0 + (i + 1) * h)) * h :=
  sum_mul_le_integral_le_sum_mul_of_monotoneOn hh (Real.exp_monotone.monotoneOn _)

example (k : ℕ) {h : ℝ} (hh : 0 < h) :
    |(∑ i ∈ range k, Real.exp (0 + i * h)) * h - ∫ x in (0 : ℝ)..0 + k * h, Real.exp x| ≤
      (Real.exp (0 + k * h) - Real.exp 0) * h :=
  (abs_sum_mul_sub_integral_le_of_monotoneOn hh (Real.exp_monotone.monotoneOn _)).1

example (k : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range k, -(0 + ((i : ℝ) + 1) * h)) * h ≤ ∫ x in (0 : ℝ)..0 + k * h, -x :=
  (sum_mul_le_integral_le_sum_mul_of_antitoneOn (f := fun x => -x) hh
    (fun _ _ _ _ hxy => neg_le_neg hxy)).1

example (k : ℕ) {h : ℝ} (hh : 0 < h) :
    |(∑ i ∈ range k, -(0 + ((i : ℝ) + 1) * h)) * h - ∫ x in (0 : ℝ)..0 + k * h, -x| ≤
      (-0 - -(0 + k * h)) * h :=
  (abs_sum_mul_sub_integral_le_of_antitoneOn (f := fun x => -x) hh
    (fun _ _ _ _ hxy => neg_le_neg hxy)).2

example {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - 0) * ∫ t in (0 : ℝ)..x, Real.exp t ≤ (x - 0) * ∫ t in (0 : ℝ)..1, Real.exp t :=
  mul_integral_le_mul_integral_of_monotoneOn (Real.exp_monotone.monotoneOn _) hx0 hx1

example {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - 0) * ∫ t in (0 : ℝ)..1, Real.exp (-t) ≤ (1 - 0) * ∫ t in (0 : ℝ)..x, Real.exp (-t) :=
  mul_integral_le_mul_integral_of_antitoneOn
    (fun _ _ _ _ h => Real.exp_le_exp.2 (neg_le_neg h)) hx0 hx1

example : Tendsto (fun M : ℕ => ∑ i ∈ range M, ((i : ℝ) + 1) / M - M * ∫ x in (0 : ℝ)..1, x)
    atTop (𝓝 ((1 - 0) / 2)) :=
  tendsto_sum_sub_mul_integral_of_contDiffOn (f := fun x => x) contDiffOn_id

end MathlibExtTest.Analysis.Integration.UniformMeshRiemannSums
