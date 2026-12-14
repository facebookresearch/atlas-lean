/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LindelofHypothesis

/-! # Tests for the Lindelöf growth exponent `C₆₂ₐ` -/

open MathlibExt.NumberTheory.LindelofHypothesisWanted

#check @MathlibExt.NumberTheory.LindelofHypothesisWanted.zeroLowerBound_holds
#print axioms MathlibExt.NumberTheory.LindelofHypothesisWanted.zeroLowerBound_holds

example : (0 : ENNReal) ≤ C62a := zeroLowerBound_holds

-- Admissible exponents are nonnegative by definition.
example (θ : ℝ) (h : IsAdmissibleExponent θ) : 0 ≤ θ := h.1
