/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.FiniteUnion

open MeasureTheory ProbabilityTheory Set

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Bool → Set Ω} (h : iIndepSet A μ) (hm : ∀ i, MeasurableSet (A i)) :
    μ.real (A false ∪ A true) = 1 - (1 - μ.real (A false)) * (1 - μ.real (A true)) := by
  simpa [Finset.prod_insert, Set.union_comm, mul_comm] using
    h.probReal_biUnion_eq_one_sub_prod ({false, true} : Finset Bool) (fun i _ ↦ hm i)
