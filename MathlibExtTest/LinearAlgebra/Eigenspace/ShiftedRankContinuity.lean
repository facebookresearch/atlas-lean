/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import MathlibExt.LinearAlgebra.Eigenspace.ShiftedRankContinuity

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.ShiftedRankContinuity

-- In positive complex dimension an eigenvalue always exists, so global continuity is impossible.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : End ℂ V) : ¬ Continuous
      (fun z : ℂ ↦ (finrank ℂ (LinearMap.range (T - z • (1 : End ℂ V))) : ℝ)) := by
  intro h
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  exact (T.continuousAt_finrank_range_sub_smul_iff a).mp h.continuousAt ha

-- Over the reals, an operator with no real eigenvalue has a continuous shifted rank everywhere.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : End ℝ V) (h : ∀ a, ¬ T.HasEigenvalue a) :
    Continuous (fun z : ℝ ↦ (finrank ℝ (LinearMap.range (T - z • (1 : End ℝ V))) : ℝ)) :=
  continuous_iff_continuousAt.mpr fun a ↦ (T.continuousAt_finrank_range_sub_smul_iff a).mpr (h a)

end MathlibExtTest.LinearAlgebra.Eigenspace.ShiftedRankContinuity
