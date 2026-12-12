/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The trace minimum for matrix fidelity

In the coordinates $Y=A^{1/2}XA^{1/2}$, write $H=(A^{1/2}BA^{1/2})^{1/2}$. Twice the gap in
the variational formula is the trace of $(Y-H)Y^{-1}(Y-H)$. It is nonnegative and vanishes
exactly when $Y=H$. Transforming back gives the unique minimizing matrix, without taking a
derivative or assuming that the inputs commute.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace Matrix
namespace FidelityMinimum

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

private lemma sqrt_posDef {A : M n} (ha : A.PosDef) : (CFC.sqrt A).PosDef := by
  apply (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
  apply isUnit_of_mul_isUnit_left (y := CFC.sqrt A)
  rw [CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg]; exact ha.isUnit

private lemma sandwich {A S : M n} (ha : A.PosDef) (hs : S.PosDef) : (S * A * S).PosDef := by
  have h := ha.conjTranspose_mul_mul_same (B := S) (mulVec_injective_iff_isUnit.mpr hs.isUnit)
  rwa [hs.isHermitian.eq] at h

private lemma right_inverse {S : M n} (hs : S.PosDef) : S * S⁻¹ = 1 :=
  S.mul_nonsing_inv ((isUnit_iff_isUnit_det S).mp hs.isUnit)

private lemma left_inverse {S : M n} (hs : S.PosDef) : S⁻¹ * S = 1 :=
  S.nonsing_inv_mul ((isUnit_iff_isUnit_det S).mp hs.isUnit)

private lemma cancel_pair {P Q : M n} (h : P * Q = 1) (Z : M n) : P * (Q * Z) = Z := by
  rw [← Matrix.mul_assoc, h, one_mul]

-- The gap in the transformed coordinates is a squared Hilbert–Schmidt norm.
private lemma square_gap {H Y : M n} (hh : H.PosDef) (hy : Y.PosDef) :
    2 * H.trace.re ≤ (Y + H * Y⁻¹ * H).trace.re ∧
      ((Y + H * Y⁻¹ * H).trace.re = 2 * H.trace.re ↔ Y = H) := by
  let Q := CFC.sqrt (Y⁻¹)
  let Z := Q * (Y - H)
  have hq : Q.PosDef := sqrt_posDef hy.inv
  have hq2 : Q * Q = Y⁻¹ := CFC.sqrt_mul_sqrt_self _ hy.inv.posSemidef.nonneg
  have he : Zᴴ * Z = Y - H - H + H * Y⁻¹ * H := by
    dsimp only [Z]
    rw [conjTranspose_mul, conjTranspose_sub, hy.isHermitian.eq, hh.isHermitian.eq,
      hq.isHermitian.eq]
    rw [show ((Y - H) * Q) * (Q * (Y - H)) = (Y - H) * (Q * Q) * (Y - H) by
      simp only [Matrix.mul_assoc], hq2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, right_inverse hy, one_mul, Matrix.mul_assoc,
      left_inverse hy, mul_one]
    abel
  have ht : (Zᴴ * Z).trace.re = (Y + H * Y⁻¹ * H).trace.re - 2 * H.trace.re := by
    rw [he]
    simp only [trace_add, trace_sub, Complex.add_re, Complex.sub_re]; ring
  have hpos := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg
  refine ⟨by linarith [hpos.1], ?_⟩
  constructor
  · intro heq
    have hz0 : (Zᴴ * Z).trace = 0 :=
      Complex.ext (by simp only [Complex.zero_re]; linarith) hpos.2.symm
    have hz := trace_conjTranspose_mul_self_eq_zero_iff.mp hz0
    change Q * (Y - H) = 0 at hz
    exact sub_eq_zero.mp (hq.isUnit.mul_right_injective (hz.trans (mul_zero Q).symm))
  · rintro rfl
    simp only [Z, sub_self, mul_zero, conjTranspose_zero, trace_zero, Complex.zero_re] at ht
    linarith

-- Congruence by the square root of A preserves the objective in these coordinates and
-- turns the Riccati equation into the positive square-root equation.
private lemma coordinates {A B X : M n} (ha : A.PosDef) (hb : B.PosDef) (hx : X.PosDef) :
    let S := CFC.sqrt A
    let H := CFC.sqrt (S * B * S)
    let Y := S * X * S
    (Y + H * Y⁻¹ * H).trace = (A * X + B * X⁻¹).trace ∧ (Y = H ↔ X * A * X = B) := by
  dsimp only
  let S := CFC.sqrt A
  let H := CFC.sqrt (S * B * S)
  let Y := S * X * S
  change (Y + H * Y⁻¹ * H).trace = (A * X + B * X⁻¹).trace ∧ (Y = H ↔ X * A * X = B)
  have hs : S.PosDef := sqrt_posDef ha
  have hs2 : S * S = A := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg
  have ht := sandwich hb hs
  have hh2 : H * H = S * B * S := CFC.sqrt_mul_sqrt_self _ ht.posSemidef.nonneg
  have hy : Y.PosDef := sandwich hx hs
  constructor
  · have h1 : Y.trace = (A * X).trace := by dsimp only [Y]; rw [trace_mul_cycle, hs2]
    have h2 : (H * Y⁻¹ * H).trace = (B * X⁻¹).trace := by
      rw [trace_mul_cycle, hh2]; dsimp only [Y]
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      rw [show S * B * S * (S⁻¹ * (X⁻¹ * S⁻¹)) = S * (B * X⁻¹) * S⁻¹ by
        simp only [Matrix.mul_assoc, cancel_pair (right_inverse hs)], trace_mul_cycle,
        left_inverse hs, one_mul]
    rw [trace_add, trace_add, h1, h2]
  · have hyy : Y * Y = S * (X * A * X) * S := by
      dsimp only [Y]; rw [← hs2]; simp only [Matrix.mul_assoc]
    have hiff : Y = H ↔ Y * Y = S * B * S := by
      rw [eq_comm]; exact CFC.sqrt_eq_iff _ _ ht.posSemidef.nonneg hy.posSemidef.nonneg
    rw [hiff, hyy, hs.isUnit.mul_left_inj, hs.isUnit.mul_right_inj]

end FidelityMinimum

open FidelityMinimum in
/-- **Variational trace formula for the fidelity of positive definite matrices.**
For Hermitian $A,B\succ0$, the minimum of $\tfrac12\operatorname{tr}(AX+BX^{-1})$ over all
$X\succ0$ is the unsquared fidelity $\operatorname{tr}\sqrt{A^{1/2}BA^{1/2}}$.
Equality holds exactly when $XAX=B$. Its unique positive solution is the geometric mean of
$A^{-1}$ and $B$, written explicitly as $A^{-1/2}\sqrt{A^{1/2}BA^{1/2}}\,A^{-1/2}$.
The real parts give the real trace values in the objective; there is no trace normalization.

Source: R. Bhatia, T. Jain and Y. Lim, *On the Bures–Wasserstein distance between positive
definite matrices*, Expositiones Mathematicae 37 (2019), 165–191
(https://doi.org/10.1016/j.exmath.2018.01.002), read in arXiv:1712.01504v1, Theorem 2(i),
(15) and its proof, p. 6 (https://arxiv.org/pdf/1712.01504v1#page=6). On p. 7 they refer to
P. M. Alberti [2] and A. Uhlmann [35] for different proofs of Theorem 2; neither was read. -/
theorem PosDef.fidelity_trace_minimum {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosDef) (hb : B.PosDef) :
    let S := CFC.sqrt A
    let H := CFC.sqrt (S * B * S)
    let G := S⁻¹ * H * S⁻¹
    let cost (X : Matrix (Fin n) (Fin n) ℂ) := (A * X + B * X⁻¹).trace.re / 2
    IsLeast {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef ∧ cost X = v} H.trace.re ∧
      G.PosDef ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef →
        (cost X = H.trace.re ↔ X * A * X = B) ∧ (X * A * X = B ↔ X = G) := by
  let S := CFC.sqrt A
  let H := CFC.sqrt (S * B * S)
  let G := S⁻¹ * H * S⁻¹
  let cost (X : M n) := (A * X + B * X⁻¹).trace.re / 2
  change IsLeast {v : ℝ | ∃ X : M n, X.PosDef ∧ cost X = v} H.trace.re ∧ G.PosDef ∧ _
  have hs : S.PosDef := sqrt_posDef ha
  have hh : H.PosDef := sqrt_posDef (sandwich hb hs)
  have hg : G.PosDef := sandwich hh hs.inv
  have hg' : S * G * S = H := by
    dsimp only [G]
    simp only [Matrix.mul_assoc, cancel_pair (right_inverse hs), left_inverse hs, mul_one]
  have eval (X : M n) (hx : X.PosDef) :
      H.trace.re ≤ cost X ∧ (cost X = H.trace.re ↔ S * X * S = H) := by
    have h := square_gap hh (sandwich hx hs)
    have htrace : (S * X * S + H * (S * X * S)⁻¹ * H).trace = (A * X + B * X⁻¹).trace :=
      (coordinates ha hb hx).1
    rw [htrace] at h
    change H.trace.re ≤ _ / 2 ∧ (_ / 2 = H.trace.re ↔ _)
    refine ⟨by linarith [h.1], ?_⟩
    have halve : (A * X + B * X⁻¹).trace.re / 2 = H.trace.re ↔
        (A * X + B * X⁻¹).trace.re = 2 * H.trace.re := by
      constructor <;> intro he <;> linarith only [he]
    exact halve.trans h.2
  refine ⟨⟨⟨G, hg, (eval G hg).2.mpr hg'⟩, fun v ⟨X, hx, he⟩ ↦ he ▸ (eval X hx).1⟩, hg, ?_⟩
  intro X hx
  have hric : S * X * S = H ↔ X * A * X = B := (coordinates ha hb hx).2
  refine ⟨(eval X hx).2.trans hric, hric.symm.trans ?_⟩
  rw [← hg', hs.isUnit.mul_left_inj, hs.isUnit.mul_right_inj]

end Matrix
