/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Repeated derivative-reader calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluations. The
differential reader and the identifiability result for two passes are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RepeatedDerivativeReaderCalibration
open Polynomial
variable {F : Type*} [Field F]

/-- **One pass of a second-order polynomial reader.** Add the message itself, its
first derivative times the first gain, and its second derivative times the second gain.
The reader output is again a polynomial, so the same operation can be repeated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a message by field evaluations. The differential
reader is defined here. -/
noncomputable def pass (a b : F) (p : F[X]) := p+(C a*p.derivative+C b*p.derivative.derivative)

private theorem small (a b : F) (p : F[X]) (pos : 0 < p.natDegree) :
    (C a*p.derivative+C b*p.derivative.derivative).natDegree<p.natDegree := by
  apply lt_of_le_of_lt (natDegree_add_le ..); apply max_lt
  · exact (natDegree_C_mul_le ..).trans_lt ((natDegree_derivative_le p).trans_lt (by omega))
  · exact (natDegree_C_mul_le ..).trans_lt ((natDegree_derivative_le _).trans_lt
      (by have := natDegree_derivative_le p; omega))

private theorem deg (a b : F) (p : F[X]) : (pass a b p).natDegree=p.natDegree := by
  by_cases z : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero z]; simp [pass]
  exact natDegree_add_eq_left_of_natDegree_lt (small a b p (Nat.pos_of_ne_zero z))

/-- **Once- and twice-read symbols identify the message and both gains.** Work over a
characteristic-zero field. Both message degrees are bounded by $d$, the reference
degree is at least two and more than $d$ distinct field keys are observed. Equality
of both passes at every key forces both gains and the polynomial to agree. For any
affine message the second gain does not affect either pass, even if every key is read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses ordinary polynomial evaluation words. The
repeated-reader calibration and its low-degree obstruction are proved here. -/
theorem identify [CharZero F] (p q : F[X]) (a b A B : F) (d : ℕ) (S : Finset F)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (degree : 2 ≤ p.natDegree) (many : d < S.card) :
    ((∀ x∈S,(pass a b p).eval x=(pass A B q).eval x ∧
      (pass a b (pass a b p)).eval x=(pass A B (pass A B q)).eval x) ↔ p=q ∧ a=A ∧ b=B) ∧
      ∀ r s t u : F,let L : F[X] := C r*X+C s
        pass a t L=pass a u L ∧ pass a t (pass a t L)=pass a u (pass a u L) := by
  have grid (U V : F[X]) (u : U.natDegree≤d) (v : V.natDegree≤d)
      (obs : ∀ x∈S,U.eval x=V.eval x) : U=V := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : S ↦ (x:F)) Subtype.val_injective
      (fun x ↦ obs _ x.property); simpa using (max_le u v).trans_lt many
  constructor
  · constructor
    · intro fit; let Z := pass a b p
      have first : Z=pass A B q := grid _ _ (by simpa [Z,deg] using hp) (by simpa [deg] using hq)
        (fun x hx ↦ (fit x hx).1)
      have second : pass a b Z=pass A B Z := by
        conv_rhs => rw [first]
        apply grid _ _ (by simpa only [deg,Z] using hp) (by simpa only [deg] using hq)
          (fun x hx ↦ (fit x hx).2)
      have nz : 2≤Z.natDegree := by simpa only [Z,deg] using degree
      have dz := natDegree_derivative Z; have ddz := natDegree_derivative Z.derivative
      have eq : C (a-A)*Z.derivative= -C (b-B)*Z.derivative.derivative := by
        simp only [pass] at second; rw [C_sub,C_sub]; linear_combination second
      have same : a=A := by
        by_contra ne; have t := congrArg natDegree eq
        rw [natDegree_C_mul (sub_ne_zero.mpr ne)] at t
        have u : (-C (b-B)*Z.derivative.derivative).natDegree ≤
            Z.derivative.derivative.natDegree := by
          rw [← C_neg]; exact natDegree_C_mul_le ..
        omega
      subst A; rw [sub_self,C_0,zero_mul] at eq
      have nn : Z.derivative.derivative≠0 := derivative_ne_zero.mpr (by omega)
      have gain := (mul_eq_zero.mp eq.symm).resolve_right nn
      have bb : b=B := sub_eq_zero.mp (C_injective (show C (b-B)=C (0:F) by
        rw [C_0]; exact neg_eq_zero.mp gain))
      subst B; have zero : pass a b (p-q)=0 := by
        dsimp only [Z,pass] at first; simp only [pass,derivative_sub]; linear_combination first
      have cz := congrArg natDegree zero; rw [deg,natDegree_zero] at cz
      have const := eq_C_of_natDegree_eq_zero cz; rw [const] at zero
      have e : C ((p-q).coeff 0) = 0 := by
        simpa only [pass,derivative_C,derivative_zero,mul_zero,add_zero] using zero
      exact ⟨sub_eq_zero.mp (const.trans e),rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩ _ _; exact ⟨rfl,rfl⟩
  · intro r s t u; dsimp only; simp [pass,derivative_add,derivative_mul]

end MathlibExt.InformationTheory.RepeatedDerivativeReaderCalibration
