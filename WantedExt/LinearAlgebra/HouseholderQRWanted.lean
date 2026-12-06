/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.LinearAlgebra.Matrix.HouseholderQR

/-! # QR factorization by Householder reflections -/

@[expose] public section

open Matrix WithLp

namespace WantedExt.LinearAlgebra.HouseholderQRWanted

/-- **QR factorization by Householder reflections.** For a real `m × n` matrix with
`n ≤ m`, there are `s = min (m - 1) n` transformations, each identity or a unit-normal
Householder reflection on the trailing `m - k` coordinates at zero-based step `k`.
The reverse product reduces `A` to a rectangular upper triangular matrix `R`, and the
forward product is an orthogonal matrix `Q` with `A = Q * R`. Each step sends the
current trailing subcolumn to a multiple of its first coordinate vector.

The optional normals `u` store `Q` implicitly; the matrices `H` and `Q` are their
mathematical expansions. The leading arithmetic model for a trailing update is
`4 (m - k) (n - k)`. Its sum differs from `2 n² m - (2/3) n³` by at most `3 m n`,
so the relative error in the leading expression tends to zero uniformly for
`m ≥ n` as `n` grows. This is a leading operation-count model, not an exact count
including normal construction or explicit formation of `Q`. Empty dimensions and
zero subcolumns are allowed. All matrix identities use exact real arithmetic;
floating-point backward stability requires a separate rounding model.

The single-step prerequisite is
`MathlibExt.LinearAlgebra.Matrix.QR.householder_reflection_maps_to_first`.

Source: J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), UC Berkeley,
Fall 2024, Lecture 7 (4 October 2024), Householder QR algorithm and its trailing-update
cost: https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt -/
public theorem_wanted householder_qr_factorization (m n : ℕ) (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let s := min (m - 1) n
    (∃ (u : (k : Fin s) → Option (Fin (m - k.val) → ℝ))
        (H : Fin s → Matrix (Fin m) (Fin m) ℝ),
      (∀ k : Fin s,
        let e : Fin k.val ⊕ Fin (m - k.val) ≃ Fin m :=
          finSumFinEquiv.trans (finCongr (by omega))
        match u k with
        | none => H k = 1
        | some v => ‖toLp 2 v‖ = 1 ∧
            H k = Matrix.reindex e e
              (Matrix.fromBlocks (1 : Matrix (Fin k.val) (Fin k.val) ℝ) 0 0
                (1 - (2 : ℝ) • vecMulVec v v))) ∧
      (let factors := List.ofFn H
       let R := factors.reverse.prod * A
       let Q := factors.prod
       (∀ k : Fin s,
         let B := (factors.take k.val).reverse.prod * A
         let row : Fin (m - k.val) → Fin m := fun j => ⟨k.val + j.val, by omega⟩
         let col : Fin n := ⟨k.val, by omega⟩
         let x : Fin (m - k.val) → ℝ := fun j => B (row j) col
         let e₁ : Fin (m - k.val) → ℝ := Pi.single ⟨0, by omega⟩ 1
         ∃ c : ℝ,
           (match u k with
            | none => x
            | some v => (1 - (2 : ℝ) • vecMulVec v v) *ᵥ x) = c • e₁ ∧
           (fun j => (H k * B) (row j) col) = c • e₁) ∧
       (∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0) ∧
       Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ A = Q * R)) ∧
    (let updateCost : Fin s → ℝ := fun k =>
       4 * ((m - k.val : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)
     let totalCost := ∑ k : Fin s, updateCost k
     |totalCost - (2 * (n : ℝ) ^ 2 * m - (2 / 3 : ℝ) * n ^ 3)| ≤ 3 * (m : ℝ) * (n : ℝ))

end WantedExt.LinearAlgebra.HouseholderQRWanted
