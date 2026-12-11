/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination

namespace InformationTheory

open Finset

/-- **Fourier factorization of a nonbinary parity-check message.**
A parity check over a finite field has target syndrome $z$, nonzero target coefficient $h$,
and finitely many other positions with coefficients $a_i$ and independent incoming symbol
laws $p_i$. The outgoing mass for symbol $x$ is the probability that the other weighted
symbols sum to $z-hx$. These masses sum to one. For every complex additive character $C$
(a map sending zero to one and sums to products), the syndrome transform of the outgoing
message is the product of the single-position transforms $\sum_y p_i(y)C(a_i y)$. This
factorization uses the additive group of the field, not a presumed cyclic alphabet.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Normalization of the finite-field check message and the product
identity for every additive character are proved here. The statement and proof here are this
formalization’s own. -/
public theorem nonbinary_check_convolution {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] (a : I → F) (h z : F) (hh : h ≠ 0) (p : I → F → ℝ)
    (hp : ∀ i y, 0 ≤ p i y) (pn : ∀ i, ∑ y, p i y = 1) :
    let mass := fun v : I → F => ∏ i, p i (v i)
    let S := fun v : I → F => ∑ i, a i*v i
    let r := fun x : F => ∑ v : I → F, if h*x+S v=z then mass v else 0
    (∀ x, 0 ≤ r x) ∧ ∑ x, r x = 1 ∧
      ∀ (C : F → ℂ), C 0 = 1 → (∀ x y, C (x+y) = C x*C y) →
        (∑ x, (r x:ℂ)*C (z-h*x)) = ∏ i, ∑ y, (p i y:ℂ)*C (a i*y) := by
  classical
  intro mass S r
  have iff x v : h*x+S v=z ↔ x=(z-S v)/h := by
    rw [eq_div_iff hh]; constructor <;> intro e <;> linear_combination e
  have norm : ∑ v, mass v=1 := by dsimp only [mass]; rw [← Fintype.prod_sum p]; simp [pn]
  refine ⟨fun x => sum_nonneg fun v _ => by
    split <;> first | exact prod_nonneg fun i _ => hp _ _ | rfl,?_,?_⟩
  · dsimp only [r]; rw [sum_comm]; simp_rw [iff]; simpa using norm
  · intro C cz ch
    have sumC (v : I → F) (s : Finset I) : C (∑ i ∈ s, a i*v i)=∏ i ∈ s, C (a i*v i) := by
      induction s using Finset.induction_on with
      | empty => simp [cz]
      | insert i s hi ih => simp [hi,ch,ih]
    dsimp only [r]; simp only [Complex.ofReal_sum,sum_mul]
    rw [sum_comm,Fintype.prod_sum (fun i y => (p i y:ℂ)*C (a i*y))]
    apply sum_congr rfl; intro v _
    have eq (x : F) : (↑(if h*x+S v=z then mass v else 0) : ℂ)*C (z-h*x) =
        if x=(z-S v)/h then (mass v:ℂ)*C (S v) else 0 := by
      by_cases e : h*x+S v=z
      · have k : z-h*x = S v := by linear_combination -e
        rw [ite_eq_left e,ite_eq_left ((iff x v).mp e),k]
      · rw [ite_eq_right e,ite_eq_right (mt (iff x v).mpr e)]; simp
    simp_rw [eq]; simp only [sum_ite_eq',mem_univ,ite_true]; dsimp only [mass,S]
    rw [sumC,Complex.ofReal_prod,prod_mul_distrib]

end InformationTheory
