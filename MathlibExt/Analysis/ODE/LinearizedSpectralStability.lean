/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linearized spectral stability criteria

The Jacobian matrix of a map `(ι → ℝ) → ι → ℝ` in the coordinate basis, the characteristic
polynomial of a real matrix after complexification, and the spectral criteria for exponential
stability and instability of an equilibrium: every root, or some root, of the characteristic
polynomial has negative, or positive, real part. They keep the namespace of the Wilson–Cowan
stability statement that introduced them, so that other statements can use them from a proved
library.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
https://doi.org/10.1007/s10827-011-0320-5.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace WantedExt.Biology.WilsonCowanStabilityWanted

open Polynomial

noncomputable section

/-- The matrix of the actual Fréchet derivative in the coordinate basis (`0` where the map is not
differentiable). -/
def jacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- Characteristic polynomial after complexifying a real matrix. -/
def characteristic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℂ[X] :=
  (A.map Complex.ofReal).charpoly

/-- Exponential equilibrium stability criterion of Touboul and Ermentrout (2011) (proof of Theorem
1): all roots have negative real part. -/
def EquilibriumStable (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, p.IsRoot z → z.re < 0

/-- Exponential instability criterion for equilibria: some root has positive real part. -/
def EquilibriumUnstable (p : ℂ[X]) : Prop :=
  ∃ z : ℂ, p.IsRoot z ∧ 0 < z.re

end

end WantedExt.Biology.WilsonCowanStabilityWanted
