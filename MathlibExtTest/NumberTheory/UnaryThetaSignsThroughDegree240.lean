/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnaryThetaSignsThroughDegree240

import Mathlib

example : ∃ U : Polynomial ℤ, (Finset.univ.filter (fun k : Fin 241 ↦ U.coeff k = 1)).card = 13 := by
  obtain ⟨U, _, _, _, h, _⟩ := MetaMathlibExt.unary_theta_signs_through_degree_240
  exact ⟨U, h⟩
