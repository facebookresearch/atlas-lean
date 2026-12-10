/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# The determinant of a complex matrix as a real block determinant

For real square matrices `A` and `B`, `|det (A + i B)| ^ 2 = det [[A, -B], [B, A]]`.

Conjugating the real block matrix by `[[1, 0], [-i, 1]]` and `[[1, 0], [i, 1]]` over `ℂ` makes it
block upper triangular with diagonal blocks `A - i B` and `A + i B`, whose determinants are
complex conjugate.

## Main results

* `Matrix.normSq_det_add_I_smul_eq_det_fromBlocks`
-/

@[expose] public section

open Matrix Complex

namespace Matrix

/-- For real matrices `A`, `B`, `Complex.normSq (det (A + I • B)) = det (fromBlocks A (-B) B A)`
(with `A`, `B` mapped into complex matrices). -/
theorem normSq_det_add_I_smul_eq_det_fromBlocks {n : Type*} [DecidableEq n] [Fintype n]
    (A B : Matrix n n ℝ) :
    Complex.normSq (det ((A.map ((↑) : ℝ → ℂ)) + Complex.I • (B.map ((↑) : ℝ → ℂ)))) =
    det (Matrix.fromBlocks A (-B) B A) := by
  set A' := A.map ((↑) : ℝ → ℂ)
  set B' := B.map ((↑) : ℝ → ℂ)
  set M := A' + Complex.I • B'
  set Mc := A' - Complex.I • B'
  have hN : (fromBlocks A' (-B') B' A') = (algebraMap ℝ ℂ).mapMatrix (fromBlocks A (-B) B A) := by
    ext (i | i) (j | j) <;> simp [A', B', fromBlocks, RingHom.mapMatrix_apply, Matrix.map]
  have cast_det : (↑(det (fromBlocks A (-B) B A)) : ℂ) =
      det (fromBlocks A' (-B') B' A') := by
    change (algebraMap ℝ ℂ) (det (fromBlocks A (-B) B A)) = _
    rw [RingHom.map_det, hN]
  have star_det_eq : starRingEnd ℂ (det M) = det Mc := by
    have heq : (starRingEnd ℂ).mapMatrix M = Mc := by
      ext i j
      simp [M, Mc, A', B', RingHom.mapMatrix_apply, Matrix.map_apply,
        Complex.conj_ofReal, Complex.conj_I, smul_eq_mul]
      ring
    rw [RingHom.map_det, heq]
  have key : det (fromBlocks A' (-B') B' A') = det Mc * det M := by
    set L : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 (-(Complex.I • (1 : Matrix n n ℂ))) 1
    set R : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 (Complex.I • (1 : Matrix n n ℂ)) 1
    have hL_det : det L = 1 := by
      simp [L]
    have hR_det : det R = 1 := by
      simp [R]
    have hLNR : L * fromBlocks A' (-B') B' A' * R = fromBlocks Mc (-B') 0 M := by
      simp only [L, R, fromBlocks_multiply]
      congr 1
      · ext i j
        simp [Mc, A', B', smul_eq_mul]
        ring
      · ext i j
        simp [A', B']
      · ext i j
        simp [A', B', smul_eq_mul]
        linear_combination (↑(B i j) : ℂ) * I_mul_I
      · ext i j
        simp [M, A', B', smul_eq_mul]
        ring
    calc det (fromBlocks A' (-B') B' A')
        = det (L * fromBlocks A' (-B') B' A' * R) := by
          rw [det_mul, det_mul, hL_det, hR_det]; ring
      _ = det (fromBlocks Mc (-B') 0 M) := by rw [hLNR]
      _ = det Mc * det M := det_fromBlocks_zero₂₁ Mc (-B') M
  have normSq_eq : (↑(Complex.normSq (det M)) : ℂ) = det Mc * det M := by
    rw [← star_det_eq]
    simp [Complex.normSq_eq_conj_mul_self]
  have h : (↑(det (fromBlocks A (-B) B A)) : ℂ) = (↑(Complex.normSq (det M)) : ℂ) := by
    rw [cast_det, key, normSq_eq]
  exact_mod_cast h.symm

end Matrix
