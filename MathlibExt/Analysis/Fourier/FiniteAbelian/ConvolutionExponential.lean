/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Fourier conjugation of a finite group convolution exponential

The forward map is the first column of a matrix exponential, not a definition in Fourier
coordinates. The positive-sign transform is unnormalized; its inverse divides by the group order.
-/

@[expose] public section

namespace FiniteFourier

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For a complex kernel `q` on a finite abelian group, column `j` of the exponential of the
matrix `Q i j = q (i - j)` has Fourier coefficient `exp (q̂ χ) * χ j` at each character `χ`.

Sources: Sumner, Jarvis and Holland, *A tensorial approach to the inversion of group-based
phylogenetic models*, arXiv:1212.3888, §§2, 7 (translation matrices in the character basis).
-/
theorem dft_exp_circulant_col (q : G → ℂ) (j : G) (χ : AddChar G ℂ) :
    dftFun (fun i => NormedSpace.exp (Matrix.circulant q) i j) χ =
      Complex.exp (dftFun q χ) * χ j := by
  classical
  let H : Matrix (AddChar G ℂ) G ℂ := fun ψ x => ψ x
  have h : Matrix.diagonal (dftFun q) * H = H * Matrix.circulant q := by
    ext ψ k
    rw [Matrix.diagonal_mul, Matrix.mul_apply, dftFun, Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight k)
    intro x
    simp [H, AddChar.map_add_eq_mul, mul_comm, mul_left_comm]
  have he := congrArg (fun M : Matrix (AddChar G ℂ) G ℂ => M χ j)
    (Matrix.exp_mul_eq_mul_exp_of_mul_eq h)
  change (NormedSpace.exp (Matrix.diagonal (dftFun q)) * H) χ j =
    (H * NormedSpace.exp (Matrix.circulant q)) χ j at he
  rw [Matrix.exp_diagonal, Matrix.diagonal_mul, Matrix.mul_apply] at he
  have hev : NormedSpace.exp (dftFun q) χ = Complex.exp (dftFun q χ) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : AddChar G ℂ => ℂ) χ)
      (continuous_apply χ) (dftFun q)
  rw [hev] at he
  exact he.symm

/-- For a finite abelian group and complex kernel `q`, the first column `p` of `exp (circulant q)`
is the inverse Fourier transform of `exp (q̂)`, entrywise. If `|Im (q̂ χ)| < π` for every character,
`q` is the inverse transform of the entrywise principal logarithm of `p̂`.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§4, 7; the principal-strip restriction
on the logarithmic inverse is imposed here.
-/
theorem conjugation_of_mem_strip (q : G → ℂ)
    (h : ∀ χ, |(dftFun q χ).im| < Real.pi) (x : G) :
    let p := fun i => NormedSpace.exp (Matrix.circulant q) i 0
    p x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, star (χ x) * Complex.exp (dftFun q χ) ∧
    q x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, star (χ x) * Complex.log (dftFun p χ) := by
  dsimp only
  constructor
  · simpa only [dft_exp_circulant_col, AddChar.map_zero_eq_one, mul_one] using
      dft_inversion (fun i => NormedSpace.exp (Matrix.circulant q) i 0) x
  · have hl (χ : AddChar G ℂ) : Complex.log (Complex.exp (dftFun q χ)) = dftFun q χ :=
      Complex.log_exp (abs_lt.mp (h χ)).1 (abs_lt.mp (h χ)).2.le
    simpa only [dft_exp_circulant_col, AddChar.map_zero_eq_one, mul_one, hl] using dft_inversion q x

/-- For a finite abelian group of exponent dividing two (`x + x = 0` for all `x`) and any real
kernel `q`, let `p` be the first column of the exponential of `Q i j = q (i - j)`. Its Fourier
coefficients are the positive real numbers `exp (Re (q̂ χ))`. In particular `p` is their inverse
Hadamard transform and `q` is recovered by inverse transforming the real logarithms of `p̂`.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§3, 5 (binary and Klein four cases);
the exponent-two formulation follows by the same character argument.
-/
theorem hadamard_conjugation (htwo : ∀ x : G, x + x = 0) (q : G → ℝ) :
    let Q := fun x => (q x : ℂ)
    let p := fun i => NormedSpace.exp (Matrix.circulant Q) i 0
    (∀ χ, dftFun p χ = (Real.exp (dftFun Q χ).re : ℂ)) ∧
    (∀ x, p x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ,
      star (χ x) * (Real.exp (dftFun Q χ).re : ℂ)) ∧
    ∀ x, Q x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ,
      star (χ x) * (Real.log (dftFun p χ).re : ℂ) := by
  dsimp only
  let Q := fun x => (q x : ℂ)
  have hi (χ : AddChar G ℂ) (x : G) : (χ x).im = 0 := by
    have hh : χ x * χ x = 1 := by rw [← χ.map_add_eq_mul, htwo, χ.map_zero_eq_one]
    rcases mul_self_eq_one_iff.mp hh with h | h <;> simp [h]
  have hr (χ : AddChar G ℂ) : ((dftFun Q χ).re : ℂ) = dftFun Q χ := by
    apply Complex.ext
    · simp
    · simp [Q, dftFun, Complex.im_sum, Complex.mul_im, hi]
  have hp (χ : AddChar G ℂ) :
      dftFun (fun i => NormedSpace.exp (Matrix.circulant Q) i 0) χ =
        (Real.exp (dftFun Q χ).re : ℂ) := by
    rw [dft_exp_circulant_col, χ.map_zero_eq_one, mul_one, Complex.ofReal_exp, hr]
  refine ⟨hp, fun x => ?_, fun x => ?_⟩
  · simpa only [hp] using dft_inversion (fun i => NormedSpace.exp (Matrix.circulant Q) i 0) x
  · change Q x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, star (χ x) *
        (Real.log (dftFun (fun i => NormedSpace.exp (Matrix.circulant Q) i 0) χ).re : ℂ)
    simp_rw [hp, Complex.ofReal_re, Real.log_exp, hr]
    exact dft_inversion Q x

end FiniteFourier
