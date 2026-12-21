/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProperPrimeNormConductorMultiplier

#print axioms MetaMathlibExt.quadratic_order_proper_prime_norm_ideals_and_conductor_multiplier

-- The conductor-one order really is the maximal order.
example (K : Type*) [Field K] [NumberField K] :
    ((NumberField.orderOfConductor K 1).comap (integralClosure ℤ K).val).toSubring = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨0,x,x.2,by simp⟩
