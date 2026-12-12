/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Hidden parameters for quadratic evaluation slices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by evaluations. The common unknown
sampling axis and its calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlindParabolicSliceParameters
open Polynomial

/-- **One row of a quadratic ribbon evaluated at its hidden input level.** Each
row has its own constant, linear and quadratic coefficient. The latent input is
common to all rows in the same measurement column.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages at named sites. The common
uncalibrated axis for a bank of quadratic messages is defined here. -/
def ribbon (a b c t : ℝ) := a+b*t+c*t^2

private noncomputable def row (a b c : ℝ) : ℝ[X] := C a+C b*X+C c*X^2

/-- **Five uncalibrated columns fix the common axis up to an invertible affine map.**
Let the hidden levels of each model be pairwise distinct on a finite index set of
at least five columns. Assume two rows of the first model have independent pairs
of linear and quadratic coefficients. Equality of the entire table holds exactly
when there is a common affine reparametrization carrying candidate levels to original
levels and carrying every original row response to the corresponding candidate row.
No rank assumption on the candidate coefficients is made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations of bounded-degree messages.
Identification of a hidden axis from multiple quadratic responses is proved here. -/
theorem identify {I J : Type*} [Fintype J] (a b c A B D : I → ℝ) (t s : J → ℝ)
    (o p : I) (rank : b o * c p - b p * c o ≠ 0) (many : 5 ≤ Fintype.card J)
    (sep : Function.Injective s) (orig : Function.Injective t) :
    (∀ i j,ribbon (a i) (b i) (c i) (t j)=ribbon (A i) (B i) (D i) (s j)) ↔
      ∃ l h : ℝ,l≠0 ∧ (∀ j,t j=l*s j+h) ∧ ∀ i z,
        ribbon (A i) (B i) (D i) z=ribbon (a i) (b i) (c i) (l*z+h) := by
  classical
  constructor
  · intro obs
    let det := b o*c p-b p*c o
    let w := fun i ↦ row (A i-a i) (B i) (D i)
    let P := C det⁻¹*(C (c p)*w o-C (c o)*w p)
    let Q := C det⁻¹*(C (b o)*w p-C (b p)*w o)
    have ev x y z u : (row x y z).eval u=ribbon x y z u := by simp [row,ribbon]
    have vals i j : (w i).eval (s j)=b i*t j+c i*(t j)^2 := by
      have k := obs i j; dsimp only [w]; rw [ev]; dsimp only [ribbon] at *; linarith only [k]
    have calcP j : P.eval (s j)=t j := by
      simp only [P,eval_mul,eval_sub,eval_C,vals]; dsimp only [det]; field_simp [rank]; ring
    have calcQ j : Q.eval (s j)=t j^2 := by
      simp only [Q,eval_mul,eval_sub,eval_C,vals]; dsimp only [det]; field_simp [rank]; ring
    have deg x y z : (row x y z).natDegree≤2 := by dsimp [row]; compute_degree
    have lin (x y : ℝ) (i j : I) : (C det⁻¹*(C x*w i-C y*w j)).natDegree≤2 := by
      apply (natDegree_C_mul_le ..).trans; apply (natDegree_sub_le ..).trans
      exact max_le ((natDegree_C_mul_le ..).trans (deg ..)) ((natDegree_C_mul_le ..).trans (deg ..))
    have dp : P.natDegree≤2 := lin ..; have dq : Q.natDegree≤2 := lin ..
    have id : P^2=Q := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ sep (fun j ↦ by simp [calcP,calcQ])
      rw [natDegree_pow]; omega
    have d1 : P.natDegree≤1 := by have k := congrArg natDegree id; rw [natDegree_pow] at k; omega
    let l := P.coeff 1; let h := P.coeff 0
    have rep : P=C l*X+C h := eq_X_add_C_of_natDegree_le_one d1
    have clock j : t j=l*s j+h := by rw [← calcP,rep]; simp
    have nz : l≠0 := by
      intro z; have sub : Subsingleton J := ⟨fun i j ↦ orig (by rw [clock i,clock j,z]; ring)⟩
      have cap := Fintype.card_le_one_iff.mpr (@Subsingleton.elim J sub); omega
    refine ⟨l,h,nz,clock,fun i z ↦ ?_⟩
    let F := (row (a i) (b i) (c i)).comp P
    have dF : F.natDegree≤2 :=
      natDegree_comp_le.trans ((Nat.mul_le_mul (deg ..) d1).trans (by decide))
    have eq : row (A i) (B i) (D i)=F := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ sep
      · intro j; simp only [F,eval_comp,ev,calcP]; exact (obs i j).symm
      · exact lt_of_le_of_lt (max_le (deg ..) dF) (by omega)
    have k := congrArg (Polynomial.eval z) eq
    simpa only [F,eval_comp,ev,rep,eval_add,eval_mul,eval_C,eval_X] using k
  · rintro ⟨l,h,_,clock,rows⟩ i j; rw [clock,rows]

end MathlibExt.InformationTheory.BlindParabolicSliceParameters
