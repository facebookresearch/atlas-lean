/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BrennanIntegrability

/-! # Tests for Brennan's integrability problem -/

open MathlibExt.Analysis.BrennanIntegrabilityWanted

#print axioms MathlibExt.Analysis.BrennanIntegrabilityWanted.conformalDerivativeSquareIntegral_holds
#print axioms MathlibExt.Analysis.BrennanIntegrabilityWanted.trivialLowerBound_holds

-- The derivative of every conformal map onto the unit disk is square integrable.
example : UniversalIntegrability 2 := fun Omega phi h => by
  rw [DerivativeIntegrable, conformalDerivativeSquareIntegral_holds Omega phi h]
  exact ENNReal.ofReal_lt_top

example : (2 : EReal) ≤ C67 := trivialLowerBound_holds
