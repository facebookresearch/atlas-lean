/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LinearizedSpectralStability

open Polynomial WantedExt.Biology.WilsonCowanStabilityWanted

-- `X - 1` has the root `1`, of positive real part, so it is unstable.
example : EquilibriumUnstable (X - C 1 : ℂ[X]) :=
  ⟨1, Polynomial.root_X_sub_C.mpr rfl, by simp⟩

-- A nonzero constant polynomial has no roots, so it is stable.
example : EquilibriumStable (C 1 : ℂ[X]) := by
  intro z hz
  simp [Polynomial.IsRoot] at hz
