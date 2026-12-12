/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # A Jacobi coefficient for polynomial characters of split quadratic modulus -/

namespace MetaMathlibExt
open Polynomial

/-- **The split quadratic modulus has a linear Jacobi L-polynomial.**
For the character $A\mapsto\chi(A(0))\varphi(A(1))$ modulo $T(T-1)$ with at least one
factor nontrivial, the sums over monic polynomials in degrees $0,1,2,\ldots$ are
$1,\chi(-1)J(\chi,\varphi),0,\ldots$.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf),
§4, pp. 4–5, equation (4.1). -/
public theorem split_quadratic_modulus_jacobi_l_polynomial {K : Type*} [Field K] [Fintype K]
    (χ φ : MulChar K ℂ) (h : χ ≠ 1 ∨ φ ≠ 1) (n : ℕ) :
    let e := (monicEquivDegreeLT (R := K) n).trans (degreeLTEquiv K n).toEquiv
    let _inst := Fintype.ofEquiv (Fin n → K) e.symm
    (∑ A : {P : K[X] // P.Monic ∧ P.natDegree = n}, χ (A.val.eval 0) * φ (A.val.eval 1)) =
      if n = 0 then 1 else if n = 1 then χ (-1) * jacobiSum χ φ else 0 := by
  classical
  let e := (monicEquivDegreeLT (R:=K) n).trans (degreeLTEquiv K n).toEquiv
  let _inst := Fintype.ofEquiv (Fin n → K) e.symm
  have evalu (v : Fin n → K) (x : K) : (e.symm v).val.eval x=x^n+∑ i, v i*x^(i:ℕ) := by
    change (X^n+((degreeLTEquiv K n).symm v).val).eval x=_
    rw [eval_add,eval_X_pow,eval_eq_sum_degreeLTEquiv ((degreeLTEquiv K n).symm v).property]
    simp
  dsimp only; rw [← Equiv.sum_comp e.symm]; simp only [evalu]
  clear evalu _inst e
  cases n with
  | zero => simp
  | succ n =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ K))]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
      Fin.cons_succ,Fin.val_zero,Fin.val_succ,zero_pow (Nat.succ_ne_zero _),zero_add,
      pow_zero,mul_one,one_pow,Finset.sum_const_zero,mul_zero,add_zero]
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fintype.sum_unique,
        reduceCtorEq,ite_false,ite_true]
      rw [← Equiv.sum_comp (Equiv.neg K)]; simp only [Equiv.neg_apply]
      rw [jacobiSum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← neg_one_mul a,map_mul]; simp only [neg_one_mul,sub_eq_add_neg]; ring
    | succ k =>
      simp only [reduceCtorEq,ite_false]
      have evalOne (a : K) (w : Fin k → K) :
          (∑ b : K, φ (1+(a+(b+∑ j, w j))))=∑ b : K, φ b := by
        have H := Equiv.sum_comp (Equiv.addLeft (1+a+∑ j, w j)) (fun b ↦ φ b)
        change ∑ b : K, φ ((1+a+∑ j, w j)+b)=_ at H
        simpa only [add_assoc,add_comm,add_left_comm] using H
      simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) ↦ K))
        (fun v ↦ χ _ * φ (1+(_+∑ i, v i)))]
      simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
        Fin.cons_succ]
      have per (a : K) : (∑ b : K, ∑ w : Fin k → K, χ a*φ (1+(a+(b+∑ j, w j)))) =
          χ a * (∑ _ : Fin k → K, ∑ b : K, φ b) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,evalOne]
      simp_rw [per,← Finset.sum_mul]
      rcases h with H|H
      · rw [MulChar.sum_eq_zero_of_ne_one H,zero_mul]; simp
      · simp [MulChar.sum_eq_zero_of_ne_one H]

end MetaMathlibExt
