/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.TwistorIncidenceTwistorFormRealHermitianBidegree

/-! # Tests for the real Hermitian twistor form

These tests evaluate the real-part formula on positive, negative, and nonzero null twistors,
check scaling by `1 + I` on positive and negative twistors, and use the congruence witness
to obtain positive and negative values in signature coordinates.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

open Matrix ComplexConjugate
open WantedExt.Physics

namespace MathlibExtTest.Physics.TwistorIncidenceTwistorFormRealHermitianBidegree

example : 0 < (twistorForm ![1, Complex.I, 1, Complex.I]).re ∧
    (twistorForm ![1, Complex.I, 1, Complex.I]).im = 0 := by
  refine ⟨?_, (twistorForm_real_hermitian_bidegree.1 _).1⟩
  rw [(twistorForm_real_hermitian_bidegree.1 _).2]
  norm_num [twistorOmega, twistorPi, Fin.sum_univ_succ]

example : (twistorForm ![1, Complex.I, -1, -Complex.I]).re < 0 ∧
    (twistorForm ![1, Complex.I, -1, -Complex.I]).im = 0 := by
  refine ⟨?_, (twistorForm_real_hermitian_bidegree.1 _).1⟩
  rw [(twistorForm_real_hermitian_bidegree.1 _).2]
  norm_num [twistorOmega, twistorPi, Fin.sum_univ_succ]

example : (![1, Complex.I, Complex.I, -1] : Fin 4 → ℂ) ≠ 0 ∧
    twistorForm ![1, Complex.I, Complex.I, -1] = 0 := by
  constructor
  · intro h
    have hzero := congrFun h 0
    simp at hzero
  · rw [(twistorForm_real_hermitian_bidegree.1 _).2]
    norm_num [twistorOmega, twistorPi, Fin.sum_univ_succ]

example : twistorForm ((1 + Complex.I) • ![1, Complex.I, 1, Complex.I]) = 8 := by
  rw [twistorForm_real_hermitian_bidegree.2.2, (twistorForm_real_hermitian_bidegree.1 _).2]
  norm_num [twistorOmega, twistorPi, Fin.sum_univ_succ, map_add, mul_add, add_mul,
    Complex.I_mul_I]
  ring

example : twistorForm ((1 + Complex.I) • ![1, Complex.I, -1, -Complex.I]) = -8 := by
  rw [twistorForm_real_hermitian_bidegree.2.2, (twistorForm_real_hermitian_bidegree.1 _).2]
  norm_num [twistorOmega, twistorPi, Fin.sum_univ_succ, map_add, mul_add, add_mul,
    Complex.I_mul_I]
  ring

example : ∃ S : Matrix (Fin 4) (Fin 4) ℂ, IsUnit S ∧
    twistorForm (S *ᵥ ![1, Complex.I, 0, 0]) = 2 ∧
    twistorForm (S *ᵥ ![0, 0, 1, Complex.I]) = -2 := by
  obtain ⟨H, _, hform, S, hS, hcong⟩ := twistorForm_real_hermitian_bidegree.2.1
  have hquad (Z : Fin 4 → ℂ) : twistorForm (S *ᵥ Z) =
      star Z ⬝ᵥ (diagonal ![1, 1, -1, -1] *ᵥ Z) := by
    rw [hform, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hcong]
  refine ⟨S, hS, ?_, ?_⟩ <;> rw [hquad] <;>
    norm_num [dotProduct, mulVec, Fin.sum_univ_succ, Matrix.diagonal_apply]

end MathlibExtTest.Physics.TwistorIncidenceTwistorFormRealHermitianBidegree
