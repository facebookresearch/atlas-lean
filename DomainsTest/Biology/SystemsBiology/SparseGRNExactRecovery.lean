/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SparseGRNExactRecovery
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests for identification from shared time samples -/

open Matrix SparseRegulatoryNetwork

namespace SparseRegulatoryNetworkTest

-- Two samples, three genes and three candidate features: 6 ≥ 2 · 2, yet a two-term row
-- and a one-term row have identical data. This holds even after any further row transformation.
example {m : ℕ} (P : Matrix (Fin m) (Fin 2 × Fin 3) ℝ) :
    let x : Fin 2 → Fin 3 → ℝ := ![![1, 0, 1], ![0, 1, 1]]
    let f := fun (k : Fin 3) (z : Fin 3 → ℝ) => z k
    let q := fun j : Fin 3 × Fin 3 => if j.2 = 0 then (![1, 1, 0] : Fin 3 → ℝ) j.1 else 0
    let r := fun j : Fin 3 × Fin 3 => if j.2 = 0 then (![0, 0, 1] : Fin 3 → ℝ) j.1 else 0
    sensingMatrix x f P *ᵥ q = sensingMatrix x f P *ᵥ r ∧ q ≠ r := by
  intro x f q r
  constructor
  · unfold sensingMatrix
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    apply congrArg P.mulVec
    funext ⟨t, g⟩
    fin_cases t <;> by_cases hg : g = 0 <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul,
        Fin.sum_univ_succ, sampledLibrary, x, f, q, r, hg]
  · intro h
    have h₀ := congrFun h (0, 0)
    norm_num [q, r] at h₀

-- A measured decay term with value 3 and coefficient -2 contributes -6, not its absolute value.
example : sampledLibrary (T := Fin 1) (G := Fin 1) (K := Fin 1) (fun _ _ => 3)
    (fun _ z => z 0) *ᵥ (fun _ => -2) = fun _ => -6 := by
  funext t
  norm_num [sampledLibrary, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- Vertical duplication of two nonorthogonal columns with negative cross product. The
-- cross product goes from -1 to -2, and the second squared column length from 2 to 4.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let B := A.submatrix (Sum.elim id id : Fin 2 ⊕ Fin 2 → Fin 2) id
    A.col 0 ⬝ᵥ A.col 1 = -1 ∧ B.col 0 ⬝ᵥ B.col 1 = -2 ∧
      A.col 1 ⬝ᵥ A.col 1 = 2 ∧ B.col 1 ⬝ᵥ B.col 1 = 4 := by
  intro A B
  norm_num [A, B, dotProduct, Fin.sum_univ_succ]

end SparseRegulatoryNetworkTest
