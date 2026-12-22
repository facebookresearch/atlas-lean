/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.NonstationaryInformationStability

open InformationTheory MeasureTheory ProbabilityTheory Filter
open scoped Topology

-- A sequence of independent binary pairs need not have the same joint law at different uses.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → PMF (Bool × Bool)) (Z : ℕ → Ω → Bool × Bool)
    (h : ∀ j, HasLaw (Z j) (p j).toMeasure μ) (hi : iIndepFun Z μ) :=
  nonstationary_information_stability μ p Z h hi (Real.log 2)
