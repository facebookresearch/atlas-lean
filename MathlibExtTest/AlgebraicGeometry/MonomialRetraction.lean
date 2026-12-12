/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MonomialRetraction
import Mathlib.Tactic.Linter.Lint

/-! # Values of the monomial retraction on parameters and rational functions -/

noncomputable section

open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.MonomialModelRetractions

variable {k : Type} [Field k] {n : ℕ} (V : NormalVariety k n) (x : V.X.left)
  (C : CompletionChart V x) (w : Fin C.dimension → ℝ) (hw : ∀ i, 0 < w i)

private theorem value_parameter (i : Fin C.dimension) :
    (monomialRetraction V x C w hw).valuation.valuation (localToField V x (C.parameters i)) =
      Real.toNNReal (Real.exp (-w i)) := by
  rw [(monomialRetraction V x C w hw).normalized, C.parameter_expansion]
  classical
  unfold monomialNorm
  have hs : {q : NNReal | ∃ a : Fin C.dimension →₀ ℕ,
      MvPowerSeries.coeff a (MvPowerSeries.X i :
        MvPowerSeries _ (IsLocalRing.ResidueField (LocalRing V x))) ≠ 0 ∧
      q = ∏ j, Real.toNNReal (Real.exp (-w j)) ^ a j} =
      {Real.toNNReal (Real.exp (-w i))} := by
    ext q
    simp [MvPowerSeries.coeff_X, Finsupp.single_apply, Finset.prod_ite_eq, eq_comm]
  rw [hs, csSup_singleton]

example (i j : Fin C.dimension) :
    (monomialRetraction V x C w hw).valuation.valuation
      (localToField V x (C.parameters i) / localToField V x (C.parameters j)) =
      Real.toNNReal (Real.exp (-w i)) / Real.toNNReal (Real.exp (-w j)) := by
  rw [map_div₀, value_parameter, value_parameter]

#print axioms MathlibExt.AlgebraicGeometry.MonomialModelRetractions.monomialRetraction

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MonomialRetraction
