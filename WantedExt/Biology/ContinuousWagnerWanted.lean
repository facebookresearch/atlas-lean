/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Contracting
public import Domains.Biology.ContinuousWagner

/-! # Continuous Wagner network development and viability -/

@[expose] public section

namespace WantedExt.Biology.ContinuousWagnerWanted

open Filter
open scoped Topology

/-- The earliest time at which a viable trajectory passes the complete-window test. -/
noncomputable def developmentalPathLength {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ : ℕ) (σ : ℝ) (Lmax : ℕ) (h : Viable S τ σ Lmax) : ℕ := by
  classical
  exact Nat.find h

/-- The finite stopping expression; the variation test does not assert an exact fixed point. -/
noncomputable def finalExpression {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ : ℕ) (σ : ℝ) (Lmax : ℕ) (h : Viable S τ σ Lmax) : EuclideanSpace ℝ (Fin N) :=
  S (developmentalPathLength S τ σ Lmax h)

/-- Diploid mating takes the elementwise average of the parental regulatory networks. -/
noncomputable def offspringNetwork {N : ℕ} (W W' : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (W i j + W' i j) / 2

end WantedExt.Biology.ContinuousWagnerWanted
