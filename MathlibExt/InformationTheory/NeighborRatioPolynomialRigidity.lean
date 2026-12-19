/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Rigidity of ratios of neighboring polynomial evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses polynomial evaluation words
over finite fields. The neighboring cross-determinant criterion is derived here in characteristic
zero.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.NeighborRatioPolynomialRigidity
open Polynomial Finset
variable {F : Type*} [Field F] [CharZero F]

/-- **Cross-determinant for neighboring projective pairs.** Compare two polynomial
messages by the determinant of their values at $x$ and $x+h$. Its vanishing is necessary
for agreement up to a nonzero common scale on that pair. Neither entry is divided by its
value, so the test is defined even at a root.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses evaluation words for
polynomial messages. The common-scale neighboring determinant is defined here. -/
noncomputable def cross (h : F) (p q : F[X]) := p*taylor h q-q*taylor h p

/-- **Vanishing neighboring determinants on enough sites force a single global scale.**
Take two nonzero polynomials over a field of characteristic zero, a nonzero shift and
strictly more distinct test sites than the sum of their degrees. The determinant vanishes
on every test precisely when one polynomial is a nonzero scalar multiple of the other.
Common roots are permitted, and neither a reduced fraction nor a chosen leading coefficient
is part of the hypothesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses root bounds for evaluation
codes over finite fields. The neighboring-pair rigidity result here uses characteristic zero and
a nonzero shift. -/
theorem rigid (h : F) (p q : F[X]) (shift : h ≠ 0) (pn : p ≠ 0) (qn : q ≠ 0) (S : Finset F)
    (many : p.natDegree + q.natDegree < S.card) :
    (∀ x∈S,(cross h p q).eval x=0) ↔ ∃ c : F,c≠0 ∧ p=C c*q := by
  classical
  constructor
  · intro fits
    have deg : (cross h p q).natDegree ≤ p.natDegree+q.natDegree := by
      unfold cross; apply (natDegree_sub_le ..).trans; apply max_le
      · exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_taylor])
      · exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_taylor,add_comm])
    have zero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (cross h p q)
      (f := fun x : S ↦ (x:F)) Subtype.val_injective (fun x ↦ fits x x.property)
      (by simpa using deg.trans_lt many)
    let ray := fun n : ℕ ↦ (n:F)*h
    have inj : Function.Injective ray := fun _ _ eq ↦
      Nat.cast_injective (mul_right_cancel₀ shift eq)
    have fin : (ray ⁻¹' {x | q.IsRoot x}).Finite :=
      Set.Finite.preimage inj.injOn (finite_setOfPred_isRoot qn)
    obtain ⟨N,bound⟩ := fin.bddAbove
    let v := fun k : ℕ ↦ ray (N+1+k)
    have good k : q.eval (v k)≠0 := by intro bad; have stop : N+1+k ≤ N := bound bad; omega
    let c := p.eval (v 0)/q.eval (v 0)
    have cc k : p.eval (v k)=c*q.eval (v k) := by
      induction k with
      | zero => exact (div_mul_cancel₀ _ (good 0)).symm
      | succ k ih =>
        have step : v (k+1)=v k+h := by dsimp [v,ray]; push_cast; ring
        have w := congrArg (Polynomial.eval (v k)) zero
        simp only [cross,eval_sub,eval_mul,taylor_eval,eval_zero,sub_eq_zero] at w
        rw [← step,ih] at w; apply mul_left_cancel₀ (good k); linear_combination -w
    have vi : Function.Injective v := fun i j eq ↦ by have z := inj eq; omega
    have global : p=C c*q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective vi).mono
      rintro _ ⟨k,rfl⟩; simpa [eval_mul] using cc k
    refine ⟨c,?_,global⟩; intro bad; apply pn; simpa only [bad,map_zero,zero_mul] using global
  · rintro ⟨c,_,rfl⟩ x _; simp [cross,taylor_apply,mul_comp]; ring

end MathlibExt.InformationTheory.NeighborRatioPolynomialRigidity
