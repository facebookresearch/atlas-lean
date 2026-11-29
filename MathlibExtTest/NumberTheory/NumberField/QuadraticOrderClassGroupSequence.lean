/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticOrderClassGroupSequence

#check @NumberField.intQuotientMapSpanNat
#check @NumberField.classGroup_orderOfConductor_exact

/-- The surjectivity half, with the hypotheses as variables. -/
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (n : ℕ) (hn : 0 < n)
    (hunits : ∀ u : (integralClosure ℤ K)ˣ, u = 1 ∨ u = -1) :
    Function.Surjective (ClassGroup.map
      (Subalgebra.inclusion
        (NumberField.isOrder_orderOfConductor (K := K) n hn).le_integralClosure).toRingHom
      (Subalgebra.inclusion_injective
        (NumberField.isOrder_orderOfConductor (K := K) n hn).le_integralClosure)) :=
  (NumberField.classGroup_orderOfConductor_exact hK n hn hunits).1
