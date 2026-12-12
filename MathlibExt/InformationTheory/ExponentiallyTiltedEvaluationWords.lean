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
# Polynomial words with an exponential readout gain

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates message polynomials at
named points. The joint gain and message recovery on an integer grid is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ExponentiallyTiltedEvaluationWords
open Polynomial
variable {F : Type*} [Field F] [CharZero F]

/-- **Polynomial evaluation with geometric readout drift.** At position $n$ multiply
the value at the integer field element $n$ by the $n$th power of the gain base. This
convention fixes the gain at the initial site without requiring its symbol to be nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates polynomial messages
at named sites. The exponential positional gain is part of the observation model defined here. -/
def word (p : F[X]) (a : F) (n : ℕ) := a^n*p.eval (n:F)

/-- **Consecutive samples identify both the gain base and the polynomial.** Over a
characteristic-zero field let the degree bound for both messages be $d$ and let both
gain bases be nonzero. If the reference message is nonzero, the first $2d+2$ readings
determine the base and every message coefficient. No condition on the constant term,
leading coefficient normalization or individual nonzero readings is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses degree bounds to separate
polynomial words. Joint calibration under geometric drift on the integer grid is proved here. -/
theorem identify (p q : F[X]) (a b : F) (d : ℕ) (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (pn : p ≠ 0) (an : a ≠ 0) (bn : b ≠ 0) :
    (∀ i < 2*d+2,word p a i=word q b i) ↔ p=q ∧ a=b := by
  have grid (u v : F[X]) (k : ℕ) (du : u.natDegree≤k) (dv : v.natDegree≤k)
      (fit : ∀ i≤k,u.eval (i:F)=v.eval (i:F)) : u=v := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (k+1) ↦ (i.val:F))
    · intro i j h; exact Fin.ext (Nat.cast_injective h)
    · intro i; exact fit _ (by omega)
    · simp; omega
  constructor
  · intro fit; have qn : q≠0 := by
      rintro rfl; apply pn; apply grid p 0 d dp (by simp); intro i hi
      have e := fit i (by omega); simpa [word,pow_ne_zero i an] using e
    let R := fun (x : F) (P Q : F[X]) ↦ C x*(taylor 1 P)*Q
    have bound (x : F) (P Q : F[X]) (h : P.natDegree≤d) (k : Q.natDegree≤d) :
        (R x P Q).natDegree≤2*d := by
      apply natDegree_mul_le.trans; have z := natDegree_C_mul_le x (taylor 1 P)
      rw [natDegree_taylor] at z; omega
    have eq : R a p q=R b q p := by
      apply grid _ _ (2*d) (bound _ _ _ dp dq) (bound _ _ _ dq dp); intro i hi
      have l := fit i (by omega); have r := fit (i+1) (by omega)
      simp only [word,pow_succ,Nat.cast_succ] at l r
      simp only [R,eval_mul,eval_C,taylor_eval]; apply mul_left_cancel₀ (pow_ne_zero i an)
      linear_combination q.eval (i:F)*r-b*q.eval ((i:F)+1)*l
    have leading := congrArg leadingCoeff eq
    simp only [R,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor] at leading
    have ab : a=b := by
      apply mul_right_cancel₀
        (mul_ne_zero (leadingCoeff_ne_zero.mpr pn) (leadingCoeff_ne_zero.mpr qn))
      linear_combination leading
    subst b; refine ⟨grid p q d dp dq ?_,rfl⟩; intro i hi
    exact mul_left_cancel₀ (pow_ne_zero i an) (fit i (by omega))
  · rintro ⟨rfl,rfl⟩ _ _; rfl

end MathlibExt.InformationTheory.ExponentiallyTiltedEvaluationWords
