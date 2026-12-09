/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # Extended-real logarithm of a finite product -/

public section

namespace ENNReal

/-- **Logarithm of a finite product.** For any finite set `s` and any function `f` with values
in `[0, ∞]`, the extended-real logarithm of `∏ i ∈ s, f i` is `∑ i ∈ s, log (f i)`.
No finiteness or positivity condition on the factors is needed: `log 0 = ⊥`, `log ⊤ = ⊤`,
and `⊥ + ⊤ = ⊥` in `EReal`. The empty product has logarithm zero.

Source: derived here by finite-set induction from Mathlib's `ENNReal.log_mul_add`. -/
theorem log_prod {ι : Type*} (s : Finset ι) (f : ι → ENNReal) :
    log (∏ i ∈ s, f i) = ∑ i ∈ s, log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, log_mul_add, ih]

end ENNReal
