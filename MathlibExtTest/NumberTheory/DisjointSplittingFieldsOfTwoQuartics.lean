/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointSplittingFieldsOfTwoQuartics

open MetaMathlibExt Polynomial IntermediateField Module

example : Irreducible (X^4+24*X+36 : ℚ[X]) ∧ Irreducible (X^4+24*X+73 : ℚ[X]) :=
  ⟨the_disjoint_splitting_fields_of_the_two_quartics_with_linear_coefficient_twenty_four.1,
    the_disjoint_splitting_fields_of_the_two_quartics_with_linear_coefficient_twenty_four.2.1⟩
