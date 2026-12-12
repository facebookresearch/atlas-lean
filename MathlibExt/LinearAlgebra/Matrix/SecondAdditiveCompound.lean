/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Ring

/-!
# The second additive compound of a `3 × 3` matrix

In the ordered exterior-square coordinates `(01, 02, 12)`, the second additive compound acts
on eigenvalues by taking pairwise sums. In dimension three the three sums can also be written
as the trace minus each original eigenvalue. This gives a characteristic polynomial identity
and relates the compound determinant to the cubic Routh–Hurwitz test.
-/

public section

open Polynomial

namespace Matrix

variable {R : Type*}

/-- The second additive compound of a `3 × 3` matrix, in the coordinate order `(01, 02, 12)`.
Its diagonal entries are the corresponding sums of two diagonal entries of `M`; its signed
entry table is given by `Matrix.secondAdditiveCompound_eq`.

Source: A. Khan et al., [*Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)*](https://doi.org/10.1016/j.rinp.2020.103703),
Results in Physics 20 (2021), §3.1, for the compound of the reduced Jacobian.

The general coordinate formula is derived here by applying `u ∧ v ↦ Mu ∧ v + u ∧ Mv`
to the ordered basis. -/
def secondAdditiveCompound [Add R] [Neg R]
    (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 + M 1 1, M 1 2, -(M 0 2);
     M 2 1, M 0 0 + M 2 2, M 0 1;
     -(M 2 0), M 1 0, M 1 1 + M 2 2]

/-- The entry table is the definitional expansion of `Matrix.secondAdditiveCompound` in the
ordered coordinates `(01, 02, 12)`.

Source: Khan et al. (2021), [§3.1](https://doi.org/10.1016/j.rinp.2020.103703), for the compound of
the reduced Jacobian.

The general entry table is derived in the definition's documentation; this theorem unfolds it. -/
theorem secondAdditiveCompound_eq [Add R] [Neg R] (M : Matrix (Fin 3) (Fin 3) R) :
    secondAdditiveCompound M =
      !![M 0 0 + M 1 1, M 1 2, -(M 0 2);
         M 2 1, M 0 0 + M 2 2, M 0 1;
         -(M 2 0), M 1 0, M 1 1 + M 2 2] := by
  rw [secondAdditiveCompound]

/-- For a `3 × 3` matrix `M` over a commutative ring, the characteristic polynomial of the
second additive compound is `−χ_M(tr M − X)`. This identity is derived here. -/
theorem charpoly_secondAdditiveCompound [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    (secondAdditiveCompound M).charpoly = -M.charpoly.comp (C M.trace - X) := by
  simp only [charpoly_fin_three, add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp,
    secondAdditiveCompound_eq, trace_fin_three, det_fin_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.of_apply,
    Function.comp_apply, Fin.succ_zero_eq_one, map_add, map_sub, map_mul, map_neg]
  ring

/-- Over an integral domain, the roots of the characteristic polynomial of the second additive
compound are the roots of `χ_M` sent to `z ↦ tr M − z`, with multiplicity. In a splitting field,
these are the pairwise sums of the three roots, since their sum is the trace. Derived here
from `Matrix.charpoly_secondAdditiveCompound`. -/
theorem roots_charpoly_secondAdditiveCompound [CommRing R] [IsDomain R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    (secondAdditiveCompound M).charpoly.roots = M.charpoly.roots.map (M.trace - ·) := by
  have h : C M.trace - (X : R[X]) = C (-1) * X + C M.trace := by simp [sub_eq_add_neg, add_comm]
  rw [charpoly_secondAdditiveCompound, roots_neg, h,
    roots_comp_C_mul_X_add_C _ _ _ isUnit_neg_one]
  have hinv : Ring.inverse (-1 : R) = -1 := neg_eq_iff_eq_neg.mp (by
    simpa only [mul_neg_one] using Ring.inverse_mul_cancel (-1 : R) isUnit_neg_one)
  simp only [hinv, neg_one_mul, neg_sub]

/-- Over an algebraically closed field, the three eigenvalues of `M` and of its second additive
compound can be enumerated as `a, b, c` and `b + c, a + c, a + b`, respectively. Characteristic
roots are counted with algebraic multiplicity. This pairwise-sum formulation is derived here. -/
theorem exists_roots_secondAdditiveCompound [Field R] [IsAlgClosed R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    ∃ a b c : R, M.charpoly.roots = {a, b, c} ∧
      (secondAdditiveCompound M).charpoly.roots = {b + c, a + c, a + b} := by
  have hc : M.charpoly.roots.card = 3 := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
    simp
  obtain ⟨a, b, c, h⟩ := Multiset.card_eq_three.mp hc
  refine ⟨a, b, c, h, ?_⟩
  have ht : M.trace = a + b + c := by
    rw [trace_eq_sum_roots_charpoly, h]
    simp [add_assoc]
  rw [roots_charpoly_secondAdditiveCompound, h, ht]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [show a + b + c - a = b + c by ring, show a + b + c - b = a + c by ring,
    show a + b + c - c = a + b by ring]

/-- The determinant of the second additive compound of a `3 × 3` matrix is `tr M · m₂ − det M`,
where `m₂` is the degree-one coefficient of the characteristic polynomial. Derived here. -/
theorem det_secondAdditiveCompound [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    (secondAdditiveCompound M).det = M.trace * M.charpoly.coeff 1 - M.det := by
  simp only [(charpoly_coeff_fin_three M).2.1, secondAdditiveCompound_eq, det_fin_three,
    trace_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- **Trace, determinant and second-compound test.** For a real `3 × 3` matrix `M`, all its complex
eigenvalues have strictly negative real part if and only if its trace, determinant, and the
determinant of its second additive compound are all strictly negative.

Source: A. Khan et al., [*Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)*](https://doi.org/10.1016/j.rinp.2020.103703),
Results in Physics 20 (2021), §3.1, Lemma 1, for the implication from the three signs to stability.

The converse is derived here from the cubic Routh–Hurwitz equivalence and the compound determinant
identity. -/
theorem isHurwitz_iff_trace_det_secondAdditiveCompound_neg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsHurwitz ↔ M.trace < 0 ∧ M.det < 0 ∧ (secondAdditiveCompound M).det < 0 := by
  rw [isHurwitz_iff_charpoly_coeff_fin_three, (charpoly_coeff_fin_three M).1,
    (charpoly_coeff_fin_three M).2.2, det_secondAdditiveCompound]
  simp only [neg_pos, neg_mul, neg_lt_neg_iff, sub_lt_zero]

end Matrix
