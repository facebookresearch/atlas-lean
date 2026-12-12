/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralUnitCoboundariesAtTwelveAndFive

open NumberField NumberField.IsCMField MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {5} ℚ K]
    {z : K} (h : IsPrimitiveRoot z 5) : (unitsMulComplexConjInv K).range.index = 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H⟩ := fifth_cyclotomic_integral_coboundaries h
  exact H
