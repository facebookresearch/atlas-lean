/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

/-!
# The stabilizer of the primitive null vector (1,0,1)

Fixing the vector determines the third column from the first. Pairing the fixed vector
with each column in the bilinear form of signature (2,1) determines the third row.
The remaining equations force a sign and one even integral parameter.
-/

namespace MathlibExt.NumberTheory
open Matrix

/-- **The integral stabilizer of the Pythagorean null vector has an explicit two-parameter form.**
An integer $3\times3$ matrix $M$ preserves the form $x^2+y^2-z^2$ and fixes $(1,0,1)$ exactly when
$M=\begin{pmatrix}1-2m^2&-2md&2m^2\\2m&d&-2m\\-2m^2&-2md&1+2m^2\end{pmatrix}$ for some integer $m$
and some $d=\pm1$.

Source: Keith Conrad, *Pythagorean descent*, Appendix A, pp. 8–9, formula (A.7),
<https://kconrad.math.uconn.edu/blurbs/linmultialg/descentPythag.pdf>. -/
public theorem pythagorean_null_vector_integral_stabilizer (M : Matrix (Fin 3) (Fin 3) ℤ) :
    let J := diagonal (![1,1,-1] : Fin 3 → ℤ)
    let v : Fin 3 → ℤ := ![1,0,1]
    (M.transpose * J * M = J ∧ M *ᵥ v = v) ↔ ∃ m d : ℤ, (d = 1 ∨ d = -1) ∧
      M = !![1-2*m^2, -2*m*d, 2*m^2; 2*m, d, -2*m; -2*m^2, -2*m*d, 1+2*m^2] := by
  intro J v
  constructor
  · rintro ⟨iso,fix⟩
    have col (i : Fin 3) : M i 0 + M i 2 = v i := by
      simpa [v,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun fix i
    have h0 : M 0 0 + M 0 2 = 1 := col 0
    have h1 : M 1 0 + M 1 2 = 0 := col 1
    have h2 : M 2 0 + M 2 2 = 1 := col 2
    have E (i j : Fin 3) : M 0 i*M 0 j + M 1 i*M 1 j - M 2 i*M 2 j = J i j := by
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ ↦ A i j) iso
      simpa [J,Matrix.mul_apply,diagonal,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h
    have E00 : M 0 0*M 0 0 + M 1 0*M 1 0 - M 2 0*M 2 0 = 1 := E 0 0
    have E01 : M 0 0*M 0 1 + M 1 0*M 1 1 - M 2 0*M 2 1 = 0 := E 0 1
    have E02 : M 0 0*M 0 2 + M 1 0*M 1 2 - M 2 0*M 2 2 = 0 := E 0 2
    have E11 : M 0 1*M 0 1 + M 1 1*M 1 1 - M 2 1*M 2 1 = 1 := E 1 1
    have E12 : M 0 1*M 0 2 + M 1 1*M 1 2 - M 2 1*M 2 2 = 0 := E 1 2
    have u : M 0 2 = 1-M 0 0 := by omega
    have w : M 1 2 = -M 1 0 := by omega
    have t : M 2 2 = 1-M 2 0 := by omega
    rw [u,w,t] at E02 E12
    have e : M 2 0 = M 0 0-1 := by linear_combination -E00-E02
    have f : M 2 1 = M 0 1 := by linear_combination -E01-E12
    rw [e] at E00 E01; rw [f] at E01 E11
    have sq : (M 1 1)^2=1 := by linear_combination E11
    have sg : M 1 1=1 ∨ M 1 1 = -1 := by
      have : (M 1 1-1)*(M 1 1+1)=0 := by nlinarith
      rcases mul_eq_zero.mp this with h|h <;> omega
    have a : (M 1 0)^2 + 2 * M 0 0 = 2 := by linear_combination E00
    have b : M 0 1 = -M 1 0 * M 1 1 := by linear_combination E01
    have even : Even (M 1 0) := by
      apply (Int.even_pow' (by decide : 2 ≠ 0)).mp
      exact ⟨1-M 0 0,by linarith⟩
    obtain ⟨m,hm⟩ := even; refine ⟨m,M 1 1,sg,?_⟩
    have aa : M 0 0=1-2*m^2 := by rw [hm] at a; nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [u,w,t,e,f,b,aa,hm] <;> ring
  · rintro ⟨m,d,sg,rfl⟩
    rcases sg with rfl|rfl <;> constructor
    all_goals first | (ext i j; fin_cases i <;> fin_cases j <;>
                        simp [J,Matrix.mul_apply,diagonal,Fin.sum_univ_succ] <;> ring)
                    | (funext i; fin_cases i <;> simp [v,mulVec,dotProduct,Fin.sum_univ_succ])

end MathlibExt.NumberTheory
