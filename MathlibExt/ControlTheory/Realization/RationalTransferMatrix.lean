/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Realization.TransferMatrixFractions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The rational transfer matrix and similarity

For a finite state index over an arbitrary field, the characteristic polynomial gives a
common denominator for the entries of the transfer matrix of `(A,B,C,D)`. Evaluation agrees
with the resolvent formula wherever `sI - A` is nonsingular. An invertible change of state
coordinates preserves the denominator, the rational matrix, the evaluated matrices at those
points, and the Markov sequence.

## References

* Karl Johan Åström and Richard M. Murray, *Feedback Systems: An Introduction for Scientists
  and Engineers*, 2nd ed., Princeton University Press, §9.2, equations (9.4) and (9.20)
  and the calculation following (9.20). The Lean statement uses the adjugate formula to
  work over any field. Electronic edition v3.1.5 (2020-07-24):
  <https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_24Jul2020.pdf>
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, §6.5, Definition 6.5.8
  and the paragraph immediately following it (p. 286).
  <https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>
-/

public section

open Matrix
open scoped Polynomial

namespace ControlTheory.RatMatrix

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem eval_div_polynomials (s : K) (a b : K[X]) (hb : b.eval s ≠ 0) :
    RatFunc.eval (RingHom.id K) s
        (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) = a.eval s / b.eval s := by
  let r := algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b
  have hb₀ : b ≠ 0 := fun h => hb (by simp [h])
  have hden : r.denom.eval s ≠ 0 := fun h =>
    hb (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd a b) h)
  have h := congrArg (Polynomial.eval s) ((RatFunc.num_mul_eq_mul_denom_iff (x := r) hb₀).2 rfl)
  simp only [Polynomial.eval_mul] at h
  simpa only [RatFunc.eval, Polynomial.eval₂_id] using (div_eq_div_iff hden hb).2 h

private theorem sandwich_eq_of_intertwine {R : Type*} [Semiring R]
    (B : Matrix n m R) (C : Matrix p n R) (T U P Q : Matrix n n R)
    (hTU : U * T = 1) (hPQ : Q * T = T * P) :
    (C * U) * Q * (T * B) = C * P * B := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q, hPQ, Matrix.mul_assoc, ← Matrix.mul_assoc U, hTU, Matrix.one_mul]

/-- **The rational transfer matrix and similarity invariance.** Over a field and for a finite
state index type, each entry of the transfer matrix of `(A,B,C,D)` has the monic common
(not necessarily reduced) denominator `A.charpoly = det(XI - A)` and the corresponding
entry of `C adj(XI - A) B + D * A.charpoly` as numerator, with constant entries embedded as
polynomials. At each `s` with `det(sI - A) ≠ 0`, entrywise evaluation of the rational matrix
agrees with `C (sI - A)⁻¹ B + D`. For any invertible state matrix `T`, the transformed
system `(T A T⁻¹, T B, C T⁻¹, D)` has the same characteristic polynomial, the same
rational matrix, the same resolvent formula values at those regular points, and the same
Markov parameters `C A^k B` for every natural `k`, with `D` unchanged.
This is the algebraic form of Åström–Murray, §9.2, equations (9.4), (9.20) and the
following calculation, with the Markov sequence from Sontag, §6.5, Definition 6.5.8
and the paragraph immediately following it. -/
theorem rationalTransferMatrix_spec
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) :
    A.charpoly.Monic ∧
    (∀ i j, rationalTransferMatrix A B C D i j =
      algebraMap K[X] (RatFunc K)
        ((C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C) i j +
          Polynomial.C (D i j) * A.charpoly) / algebraMap K[X] (RatFunc K) A.charpoly) ∧
    (∀ s, (Matrix.scalar n s - A).det ≠ 0 →
      (rationalTransferMatrix A B C D).map (RatFunc.eval (RingHom.id K) s) =
        C * (Matrix.scalar n s - A)⁻¹ * B + D) ∧
    ∀ T : (Matrix n n K)ˣ,
      let A' := (T : Matrix n n K) * A * (↑T⁻¹ : Matrix n n K)
      let B' := (T : Matrix n n K) * B
      let C' := C * (↑T⁻¹ : Matrix n n K)
      A'.charpoly = A.charpoly ∧
      rationalTransferMatrix A' B' C' D = rationalTransferMatrix A B C D ∧
      (∀ s, (Matrix.scalar n s - A).det ≠ 0 →
        C' * (Matrix.scalar n s - A')⁻¹ * B' + D = C * (Matrix.scalar n s - A)⁻¹ * B + D) ∧
      ∀ k : ℕ, C' * A' ^ k * B' = C * A ^ k * B := by
  have hform (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (i : p) (j : m) :=
    (eq_div_iff (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)).2
      (rationalTransferMatrix_apply_mul_charpoly A B C D i j)
  have heval (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (s : K)
      (hs : (Matrix.scalar n s - A).det ≠ 0) :
      (rationalTransferMatrix A B C D).map (RatFunc.eval (RingHom.id K) s) =
        C * (Matrix.scalar n s - A)⁻¹ * B + D := by
    let φ := Polynomial.evalRingHom s
    have hP : A.charmatrix.map φ = Matrix.scalar n s - A := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, φ, h]
    have hC : (C.map Polynomial.C).map φ = C := by
      ext i j
      simp [φ]
    have hB : (B.map Polynomial.C).map φ = B := by
      ext i j
      simp [φ]
    have hN : (C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C).map φ =
        C * (Matrix.scalar n s - A).adjugate * B := by
      have hAdj := φ.map_adjugate A.charmatrix
      simp only [RingHom.mapMatrix_apply] at hAdj
      rw [Matrix.map_mul (f := φ), Matrix.map_mul (f := φ), hC, hB, hAdj, hP]
    have hχs : A.charpoly.eval s ≠ 0 := by rwa [Matrix.eval_charpoly]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    have hNij := congrArg (fun M : Matrix p m K => M i j) hN
    rw [Matrix.map_apply, hform A B C, eval_div_polynomials s _ _ hχs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Matrix.eval_charpoly,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hNij, Matrix.map_apply, φ,
      Polynomial.coe_evalRingHom]
    rw [add_div, mul_div_cancel_right₀ _ hs, div_eq_inv_mul]
  refine ⟨A.charpoly_monic, hform A B C, heval A B C, ?_⟩
  intro T
  let A' := (T : Matrix n n K) * A * (↑T⁻¹ : Matrix n n K)
  let B' := (T : Matrix n n K) * B
  let C' := C * (↑T⁻¹ : Matrix n n K)
  have hχ : A'.charpoly = A.charpoly := by
    simpa only [A', Matrix.coe_units_inv] using Matrix.charpoly_units_conj T A
  have hA : A' * (T : Matrix n n K) = (T : Matrix n n K) * A := by
    simp [A', Matrix.mul_assoc]
  have hP := Matrix.charmatrix_mul_map_C_of_mul_eq_mul hA
  have hdet : A'.charmatrix.det = A.charmatrix.det := hχ
  have hAdj : A'.charmatrix.adjugate * (T : Matrix n n K).map Polynomial.C =
      (T : Matrix n n K).map Polynomial.C * A.charmatrix.adjugate := by
    apply (Matrix.isRegular_of_isLeftRegular_det (A := A'.charmatrix)
      A'.charpoly_monic.isRegular.left).left
    dsimp only
    calc
      _ = A'.charmatrix.det • (T : Matrix n n K).map Polynomial.C := by
        rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      _ = A.charmatrix.det • (T : Matrix n n K).map Polynomial.C := by rw [hdet]
      _ = _ := by
        rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one]
  have hU : (↑T⁻¹ : Matrix n n K) * (T : Matrix n n K) = 1 := T.inv_val
  have hUP : (↑T⁻¹ : Matrix n n K).map Polynomial.C * (T : Matrix n n K).map Polynomial.C = 1 := by
    rw [← Matrix.map_mul (f := Polynomial.C), hU]
    exact map_one (Polynomial.C.mapMatrix)
  have hN : C'.map Polynomial.C * A'.charmatrix.adjugate * B'.map Polynomial.C =
      C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C := by
    simpa only [B', C', Matrix.map_mul] using
      sandwich_eq_of_intertwine (B.map Polynomial.C) (C.map Polynomial.C) _ _ _ _ hUP hAdj
  have hG : rationalTransferMatrix A' B' C' D = rationalTransferMatrix A B C D := by
    ext i j
    rw [hform A' B' C', hform A B C, hχ, hN]
  refine ⟨hχ, hG, ?_, ?_⟩
  · intro s hs
    have hs' : (Matrix.scalar n s - A').det ≠ 0 := by
      rwa [← Matrix.eval_charpoly, hχ, Matrix.eval_charpoly]
    rw [← heval A' B' C' s hs', hG, heval A B C s hs]
  · intro k
    exact sandwich_eq_of_intertwine B C _ _ _ _ hU
      ((show SemiconjBy (T : Matrix n n K) A A' from hA.symm).pow_right k).eq.symm

end ControlTheory.RatMatrix
