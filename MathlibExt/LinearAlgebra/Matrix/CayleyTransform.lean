/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

/-!
# The Cayley transform and `J`-skew matrices

For finite real matrices, if `1 - H` is invertible with inverse `A`, the Cayley transform
`C = A (1 + H)` preserves the bilinear form `J` (`Cᵀ J C = J`) if and only if `H` is `J`-skew
(`Hᵀ J + J H = 0`).

## Main declarations

* `Matrix.cayley_transpose_mul_mul_eq_iff`
-/

@[expose] public section

open Matrix

namespace Matrix

/-- For finite real matrices, if `A` is the inverse of `1 - H`, then
`(A (1 + H))ᵀ J (A (1 + H)) = J` if and only if `Hᵀ J + J H = 0`. -/
theorem cayley_transpose_mul_mul_eq_iff {n : Type} [Fintype n] [DecidableEq n]
    (J H A : Matrix n n ℝ)
    (hleft : A * (1 - H) = 1)
    (hright : (1 - H) * A = 1) :
    Matrix.transpose (A * (1 + H)) * J * (A * (1 + H)) = J ↔
      Matrix.transpose H * J + J * H = 0 := by
  constructor
  · intro hs
    have hSC :
        (A * (1 + H)) * (1 - H) = 1 + H := by
      calc
        (A * (1 + H)) * (1 - H) =
            (A * (1 - H)) * (1 + H) := by
              noncomm_ring
        _ = 1 * (1 + H) := by rw [hleft]
        _ = 1 + H := by simp
    have hSCt :
        Matrix.transpose (1 - H) *
            Matrix.transpose (A * (1 + H)) =
          Matrix.transpose (1 + H) := by
      calc
        Matrix.transpose (1 - H) *
            Matrix.transpose (A * (1 + H)) =
          Matrix.transpose ((A * (1 + H)) * (1 - H)) :=
            (Matrix.transpose_mul _ _).symm
        _ = Matrix.transpose (1 + H) :=
          congrArg
            (fun X : Matrix n n ℝ => Matrix.transpose X)
            hSC
    have hkey :
        Matrix.transpose (1 + H) * J * (1 + H) =
          Matrix.transpose (1 - H) * J * (1 - H) := by
      calc
        Matrix.transpose (1 + H) * J * (1 + H) =
            (Matrix.transpose (1 - H) *
              Matrix.transpose (A * (1 + H))) *
              J * ((A * (1 + H)) * (1 - H)) := by
                rw [hSCt, hSC]
        _ = Matrix.transpose (1 - H) *
              (Matrix.transpose (A * (1 + H)) * J *
                (A * (1 + H))) * (1 - H) := by
                  noncomm_ring
        _ = Matrix.transpose (1 - H) * J * (1 - H) := by
              rw [hs]
    have htplus :
        Matrix.transpose (1 + H) = 1 + Matrix.transpose H := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := by
          intro h
          exact hij h.symm
        simp [hij, hji]
    have htminus :
        Matrix.transpose (1 - H) = 1 - Matrix.transpose H := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := by
          intro h
          exact hij h.symm
        simp [hij, hji]
    rw [htplus, htminus] at hkey
    have hdouble :
        (Matrix.transpose H * J + J * H) +
            (Matrix.transpose H * J + J * H) = 0 := by
      calc
        (Matrix.transpose H * J + J * H) +
            (Matrix.transpose H * J + J * H) =
          (1 + Matrix.transpose H) * J * (1 + H) -
            (1 - Matrix.transpose H) * J * (1 - H) := by
              noncomm_ring
        _ = 0 := by
          rw [hkey]
          simp
    funext i j
    have hij :=
      congrArg (fun M : Matrix n n ℝ => M i j) hdouble
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
    linarith
  · intro hham
    have hkey' :
        (1 + Matrix.transpose H) * J * (1 + H) =
          (1 - Matrix.transpose H) * J * (1 - H) := by
      calc
        (1 + Matrix.transpose H) * J * (1 + H) =
            (1 - Matrix.transpose H) * J * (1 - H) +
              ((Matrix.transpose H * J + J * H) +
                (Matrix.transpose H * J + J * H)) := by
                  noncomm_ring
        _ = (1 - Matrix.transpose H) * J * (1 - H) := by
              rw [hham]
              simp
    have htplus :
        Matrix.transpose (1 + H) = 1 + Matrix.transpose H := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := by
          intro h
          exact hij h.symm
        simp [hij, hji]
    have htminus :
        Matrix.transpose (1 - H) = 1 - Matrix.transpose H := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := by
          intro h
          exact hij h.symm
        simp [hij, hji]
    have hkey :
        Matrix.transpose (1 + H) * J * (1 + H) =
          Matrix.transpose (1 - H) * J * (1 - H) := by
      rw [htplus, htminus]
      exact hkey'
    have hAH : A * H = H * A := by
      calc
        A * H = A - A * (1 - H) := by
          noncomm_ring
        _ = A - 1 :=
          congrArg (fun X : Matrix n n ℝ => A - X) hleft
        _ = A - (1 - H) * A :=
          congrArg (fun X : Matrix n n ℝ => A - X) hright.symm
        _ = H * A := by
          noncomm_ring
    have hcomm :
        A * (1 + H) = (1 + H) * A := by
      calc
        A * (1 + H) = A + A * H := by
          noncomm_ring
        _ = A + H * A := by rw [hAH]
        _ = (1 + H) * A := by
          noncomm_ring
    have hCAt :
        Matrix.transpose A * Matrix.transpose (1 - H) = 1 := by
      calc
        Matrix.transpose A * Matrix.transpose (1 - H) =
            Matrix.transpose ((1 - H) * A) :=
              (Matrix.transpose_mul _ _).symm
        _ = Matrix.transpose 1 :=
          congrArg
            (fun X : Matrix n n ℝ => Matrix.transpose X)
            hright
        _ = 1 := by simp
    calc
      Matrix.transpose (A * (1 + H)) * J * (A * (1 + H)) =
          Matrix.transpose ((1 + H) * A) * J * ((1 + H) * A) := by
            exact
              congrArg
                (fun S : Matrix n n ℝ =>
                  Matrix.transpose S * J * S)
                hcomm
      _ = Matrix.transpose A *
            (Matrix.transpose (1 + H) * J * (1 + H)) * A := by
              rw [Matrix.transpose_mul]
              noncomm_ring
      _ = Matrix.transpose A *
            (Matrix.transpose (1 - H) * J * (1 - H)) * A := by
              rw [hkey]
      _ = (Matrix.transpose A * Matrix.transpose (1 - H)) *
            J * ((1 - H) * A) := by
              noncomm_ring
      _ = J := by
        rw [hCAt, hright]
        simp

end Matrix
