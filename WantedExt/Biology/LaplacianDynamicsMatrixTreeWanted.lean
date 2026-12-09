/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.LaplacianDynamicsMatrixTree

/-!
# Laplacian dynamics and matrix-tree steady states of regulatory microstates
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open Matrix Finset
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- The Laplacian is the transpose of the rate matrix: `𝓛(G) = Qᵀ`, so `𝓛(G) u = 0` is
`u Q = 0`. -/
theorem laplacian_eq_transpose_rateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : laplacian W = (rateMatrix W)ᵀ := by
  ext j i
  by_cases h : j = i
  · subst h
    simp [laplacian, rateMatrix]
  · simp [laplacian, rateMatrix, h, Ne.symm h]

/-- Every positive-rate edge has a positive-rate reverse edge. -/
def Reversible {V : Type*} (W : V → V → ℝ) : Prop :=
  ∀ i j, 0 < W i j → 0 < W j i

/-- A path of `n` positive-rate edges from `r` to `j`, as vertices `v 0, …, v n`. -/
def IsPath {V : Type*} (W : V → V → ℝ) (r j : V) (n : ℕ) (v : Fin (n + 1) → V) : Prop :=
  v 0 = r ∧ v (Fin.last n) = j ∧ ∀ k : Fin n, 0 < W (v k.castSucc) (v k.succ)

/-- The detailed-balance product `∏_{k} W(v_k, v_{k+1}) / W(v_{k+1}, v_k)` along a path. -/
noncomputable def pathWeight {V : Type*} (W : V → V → ℝ) (n : ℕ) (v : Fin (n + 1) → V) : ℝ :=
  ∏ k : Fin n, W (v k.castSucc) (v k.succ) / W (v k.succ) (v k.castSucc)

end WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
