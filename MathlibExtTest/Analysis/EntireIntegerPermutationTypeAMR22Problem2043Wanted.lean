/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EntireIntegerPermutationTypeAMR22Problem2043Wanted

namespace MathlibExt.Analysis.EntireIntegerPermutationTypeAMR22Problem2043Wanted

/-- The integer statement is proved and available under its name. -/
example : ¬ integerPermutationTypePi := integerPermutationTypePi_refuted

/-- The positive-integer statement is proved and available under its name. -/
example : ¬ positiveIntegerPermutationTypePi := positiveIntegerPermutationTypePi_refuted

/-- Spelled out: some transcendental entire function permutes the integers and is not at least of
order `1`, type `π`. -/
example : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Complex.IsTranscendental f ∧
    Set.BijOn f (Set.range ((↑) : ℤ → ℂ)) (Set.range ((↑) : ℤ → ℂ)) ∧
    ¬ IsAtLeastOrderOneTypePi f := by
  by_contra h
  push Not at h
  exact integerPermutationTypePi_refuted fun f hd ht hb => h f hd ht hb

end MathlibExt.Analysis.EntireIntegerPermutationTypeAMR22Problem2043Wanted
