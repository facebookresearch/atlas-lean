/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTestTailConverse

open MeasureTheory InformationTheory Set

-- The same test and the threshold one work in both directions.
example (μ : Measure Bool) (p q t : Bool → ℝ) (hp : Integrable p μ) (hq : Integrable q μ)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, 0 ≤ q x) (ht : ∀ x, t x ∈ Icc 0 1) :
    (∫ x, q x * t x ∂μ) - (∫ x, p x * t x ∂μ) ≤ ∫ x in {x | p x < q x}, q x ∂μ := by
  simpa only [div_one, one_mul] using (binary_test_likelihood_tail_converse μ p q t hp hq
    .of_discrete .of_discrete h0 h1 .of_discrete ht (by norm_num : (0:ℝ) < 1)).2
