/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Three stride readings with an unknown background

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups symbols at geometric evaluation sites. The
three-stride experiment with a hidden multiplier and background is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ThreeStrideBackgroundFolds
open Polynomial
variable {F : Type*} [Field F]

/-- **Named-site reading at one of the geometric strides.** The message is evaluated
at the site times the multiplier to the stride power. A background polynomial is
always evaluated at the original site and is the same in all three channels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan folds consecutive evaluations at geometric keys. The
fixed-background readout is defined here. -/
def sample (p h : F[X]) (a : F) (j : ℕ) (x : F) := h.eval x + p.eval (a^j*x)

private theorem coeff_dilate (p : F[X]) (a : F) (k : ℕ) :
    (p.comp (C a*X)).coeff k=p.coeff k*a^k := by
  induction p using Polynomial.induction_on' with
  | add f g ih jh => rw [add_comp,coeff_add,coeff_add,ih,jh,add_mul]
  | monomial n b =>
    rw [monomial_comp,mul_pow,← mul_assoc,← C_pow,← C_mul,coeff_C_mul_X_pow,coeff_monomial]
    by_cases h : k=n <;> simp [h]

/-- **Three channels identify exactly the active multiplier powers.** All four message
and background polynomials have degree at most the common bound, and the number of
named field keys exceeds that bound. At every degree the sum of message and background
coefficients is identified. Wherever the reference message coefficient is nonzero and
the multiplier power differs from one, the coefficient and that power are determined
separately. Else the competing coefficient must be zero or its multiplier power one.
Together these conditions are sufficient, also in positive characteristic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses geometric evaluations. The blind calibration with
a polynomial background is derived here. -/
theorem fibers [DecidableEq F] (p h q g : F[X]) (a b : F) (d : ℕ) (S : Finset F)
    (hp : p.natDegree ≤ d) (hh : h.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (many : d < S.card) :
    (∀ j < 3,∀ x∈S,sample p h a j x=sample q g b j x) ↔
      ∀ k, h.coeff k+p.coeff k=g.coeff k+q.coeff k ∧
        (if p.coeff k*(a^k-1)=0 then q.coeff k*(b^k-1)=0
         else p.coeff k=q.coeff k ∧ a^k=b^k) := by
  let W := fun (f e : F[X]) (t : F) (j : ℕ) ↦ e+f.comp (C (t^j)*X)
  have coeff f e t j k : (W f e t j).coeff k=e.coeff k+f.coeff k*(t^k)^j := by
    simp only [W,coeff_add,coeff_dilate,← pow_mul]; rw [Nat.mul_comm j k]
  have bound f e t j (df : f.natDegree≤d) (de : e.natDegree≤d) : (W f e t j).natDegree≤d := by
    apply (natDegree_add_le ..).trans; apply max_le de
    have lin := natDegree_C_mul_le (t^j) (X : F[X]); rw [natDegree_X] at lin
    rw [natDegree_comp]; exact (Nat.mul_le_mul df lin).trans (by simp)
  have grid : (∀ j<3,∀ x∈S,sample p h a j x=sample q g b j x) ↔
      ∀ j<3,W p h a j=W q g b j := by
    constructor
    · intro obs j hj; apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun z : S ↦ (z:F))
        Subtype.val_injective (fun z ↦ by simpa [W,sample,eval_comp] using obs j hj z z.property)
      simpa using (max_le (bound _ _ _ _ hp hh) (bound _ _ _ _ hq hg)).trans_lt many
    · intro obs j hj x _; simpa [W,sample,eval_comp] using congrArg (Polynomial.eval x) (obs j hj)
  rw [grid]; constructor
  · intro obs k; have eq j (hj : j<3) := congrArg (fun P : F[X] ↦ P.coeff k) (obs j hj)
    have z := eq 0 (by decide); have o := eq 1 (by decide); have u := eq 2 (by decide)
    simp only [coeff,pow_zero,pow_one,mul_one] at z o u; refine ⟨z,?_⟩; split
    · rename_i silent; linear_combination z-o+silent
    · rename_i active; have gain : a^k=b^k := by
        apply mul_right_cancel₀ active; linear_combination u-(1+b^k)*o+b^k*z
      rw [← gain] at o; refine ⟨?_,gain⟩
      apply mul_right_cancel₀ (right_ne_zero_of_mul active); linear_combination o-z
  · intro fit j hj; ext k; rw [coeff,coeff]; obtain ⟨sum,rest⟩ := fit k
    split at rest
    · rename_i silent; rcases mul_eq_zero.mp silent with pz|az <;>
        rcases mul_eq_zero.mp rest with qz|bz <;>
        simp_all only [sub_eq_zero,one_pow,mul_one,zero_mul,add_zero]
    · rw [rest.1,rest.2]; rw [rest.1] at sum; rw [add_right_cancel sum]

end MathlibExt.InformationTheory.ThreeStrideBackgroundFolds
