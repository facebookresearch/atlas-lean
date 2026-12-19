/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Consimilarity of invertible complex matrices

Entrywise conjugation, not conjugate transpose, occurs in a change of basis for an antilinear
map. Squaring that map gives the ordinary linear map with matrix $A\overline A$. For invertible
matrices similarity of these squares is also sufficient: a suitable real parameter combines a
similarity intertwiner and its conjugate partner into an invertible consimilarity intertwiner.
-/

namespace Matrix

open Polynomial
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev bar : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix

private lemma bar_bar (M : Matrix n n ℂ) : bar (bar M) = M := by
  ext i j; exact starRingEnd_self_apply (M i j)

private lemma bar_smul (c : ℂ) (M : Matrix n n ℂ) : bar (c • M) = conj c • bar M :=
  Matrix.map_smul' _ _ _ (map_mul _)

private lemma combine_intertwiners (A B Q : Matrix n n ℂ) (P : (Matrix n n ℂ)ˣ)
    (hp : A * bar P.val = Q * B) (hq : A * bar Q = P.val * B) :
    ∃ S : (Matrix n n ℂ)ˣ, A * bar S.val = S.val * B := by
  -- At real parameters the coefficients of P and Q are complex conjugates; at i only P remains.
  let pencil (z : ℂ) := (z + Complex.I) • P.val + (z - Complex.I) • Q
  let M : Matrix n n ℂ[X] := of fun i j ↦
    (X + C Complex.I) * C (P.val i j) + (X - C Complex.I) * C (Q i j)
  have ev (z : ℂ) : M.det.eval z = (pencil z).det := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det]; congr 1; ext i j
    change eval z ((X + C Complex.I) * C (P.val i j) + (X - C Complex.I) * C (Q i j)) =
      (z + Complex.I) * P.val i j + (z - Complex.I) * Q i j
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have nonzero : M.det.eval Complex.I ≠ 0 := by
    rw [ev]; simp only [pencil, sub_self, zero_smul, add_zero, det_smul]
    have nz : Complex.I + Complex.I ≠ 0 := by
      intro h; have e := congrArg Complex.im h; norm_num at e
    exact mul_ne_zero (pow_ne_zero _ nz) ((isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have exists_unit : ∃ t : ℝ, IsUnit (pencil t) := by
    by_contra! bad
    have zero : M.det = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
      rintro _ ⟨t, rfl⟩; change M.det.eval (t : ℂ) = 0; rw [ev]
      by_contra ne; exact bad t ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))
    exact nonzero (by simp [zero])
  obtain ⟨t, ht⟩ := exists_unit
  refine ⟨ht.unit, ?_⟩; rw [IsUnit.unit_spec]
  simp only [pencil, map_add, bar_smul, map_sub, Complex.conj_ofReal, Complex.conj_I,
    sub_neg_eq_add, ← sub_eq_add_neg, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hp, hq,
    add_comm]

/-- **Consimilarity of nonsingular complex matrices.** Let $A,B$ be invertible complex square
matrices of the same finite size and let a bar denote entrywise complex conjugation. There is an
invertible complex matrix $S$ with $B=S^{-1}A\overline S$ if and only if $A\overline A$ is
similar over the complex numbers to $B\overline B$.

Source: J. Vermeer, *On (Con)similarities and Congruences Between $A$ and $A^*$, $A^T$ or
$\overline A$*, Electron. J. Linear Algebra 17 (2008), 258–283,
[DOI](https://doi.org/10.13001/1081-3810.1262), Theorem 3.1(1), p. 264. Vermeer cites
Bevis–Hall–Hartwig [1] or Hong–Horn [5] (not read) for the general criterion, which also requires
matching ranks of the alternating products up to the matrix size. The invertible case here
follows since all those products have full rank. -/
public theorem consimilar_iff_similar_conjugateProducts (A B : (Matrix n n ℂ)ˣ) :
    (∃ S : (Matrix n n ℂ)ˣ, B.val = (↑S⁻¹ : Matrix n n ℂ) * A.val * S.val.map (starRingEnd ℂ)) ↔
      ∃ P : (Matrix n n ℂ)ˣ, (↑P⁻¹ : Matrix n n ℂ) * (A.val * A.val.map (starRingEnd ℂ)) * P.val =
        B.val * B.val.map (starRingEnd ℂ) := by
  change (∃ S : (Matrix n n ℂ)ˣ, B.val = (↑S⁻¹ : Matrix n n ℂ) * A.val * bar S.val) ↔
    ∃ P : (Matrix n n ℂ)ˣ, (↑P⁻¹ : Matrix n n ℂ) * (A.val * bar A.val) * P.val = B.val * bar B.val
  constructor
  · rintro ⟨S, h⟩
    have e : A.val * bar S.val = S.val * B.val := by rw [h]; simp [← Matrix.mul_assoc, bar]
    have ec : bar A.val * S.val = bar S.val * bar B.val := by
      simpa only [map_mul, bar_bar] using congrArg bar e
    have inter : (A.val * bar A.val) * S.val = S.val * (B.val * bar B.val) := by
      rw [Matrix.mul_assoc, ec, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
    exact ⟨S, by rw [Matrix.mul_assoc, inter, Units.inv_mul_cancel_left]⟩
  · rintro ⟨P, h⟩
    have inter : A.val * (bar A.val * P.val) = P.val * (B.val * bar B.val) := by
      simpa only [← Matrix.mul_assoc, Units.mul_inv, one_mul] using congrArg (P.val * ·) h
    let Q := A.val * bar P.val * (↑B⁻¹ : Matrix n n ℂ)
    have hp : A.val * bar P.val = Q * B.val := by simp [Q, Matrix.mul_assoc]
    have hq : A.val * bar Q = P.val * B.val := by
      have inv : bar B.val * bar (↑B⁻¹ : Matrix n n ℂ) = 1 := by rw [← map_mul]; simp
      simp only [Q, map_mul, bar_bar]
      calc A.val * (bar A.val * P.val * bar (↑B⁻¹ : Matrix n n ℂ)) =
            (A.val * (bar A.val * P.val)) * bar (↑B⁻¹ : Matrix n n ℂ) := by simp [Matrix.mul_assoc]
           _ = _ := by rw [inter]; simp only [Matrix.mul_assoc, inv, mul_one]
    obtain ⟨S, e⟩ := combine_intertwiners A.val B.val Q P hp hq
    exact ⟨S, by rw [Matrix.mul_assoc, e, Units.inv_mul_cancel_left]⟩

end Matrix
