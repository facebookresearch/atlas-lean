/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Joint calibration of a reciprocal leak on polynomial symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes a message by field
evaluations. The nonlinear response model and its simultaneous coefficient and message recovery
are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ReciprocalLeakEvaluationCalibration
open Polynomial
variable {F : Type*} [Field F]

/-- **Evaluation symbol with direct and reciprocal components.** For a nonzero symbol
$y$, a reader reports $ay+c+b/y$. The offset and both gains are shared across evaluation
sites. The formal expression uses field division, but the identification claim does not
use any measurement at a zero of either candidate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates a polynomial to
encode a message. This reciprocal-response model is defined here. -/
def readout (p : F[X]) (a b c x : F) := a*p.eval x+c+b/p.eval x

/-- **The poles fix the monic message and all remaining response parameters.**
Two monic messages have degrees at most $d$, the reference is nonconstant, and both
reciprocal gains are nonzero. Given more than $3d$ distinct nonroot sites, equal
readings imply that the messages, the direct gains, reciprocal gains and offsets all
coincide. The direct gains, unlike the reciprocal gains, may vanish.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses degree bounds to compare
evaluation words. Identification with an unknown direct and reciprocal gain is proved here. -/
theorem identify (p q : F[X]) (a b c A B D : F) (d : ℕ) (S : Finset F)
    (pm : p.Monic) (qm : q.Monic) (hi : 0 < p.natDegree) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (bn : b ≠ 0) (Bn : B ≠ 0) (many : 3 * d < S.card)
    (safe : ∀ x ∈ S, p.eval x ≠ 0 ∧ q.eval x ≠ 0) :
    (∀ x∈S,readout p a b c x=readout q A B D x) ↔ p=q ∧ a=A ∧ b=B ∧ c=D := by
  classical
  let N := fun (p : F[X]) a b c ↦ (C a*p+C c)*p+C b
  have deg (p : F[X]) (a b c : F) (hp : p.natDegree≤d) : (N p a b c).natDegree≤2*d := by
    apply (natDegree_add_le ..).trans; apply max_le
    · apply natDegree_mul_le.trans; have h := natDegree_add_le (C a*p) (C c)
      have k := natDegree_C_mul_le a p; rw [natDegree_C] at h; omega
    · simp
  constructor
  · intro obs; have eq : N p a b c*q=N q A B D*p := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:F)) Subtype.val_injective
      · intro i; have e := obs i i.property; dsimp only [readout] at e
        field_simp [(safe i i.property).1,(safe i i.property).2] at e
        simp only [N,eval_mul,eval_add,eval_C]; linear_combination e
      · have h := natDegree_mul_le (p := N p a b c) (q := q)
        have l := natDegree_mul_le (p := N q A B D) (q := p)
        have u := deg p a b c hp; have v := deg q A B D hq; simp only [Fintype.card_coe]; omega
    have divides (p q : F[X]) (a b c A B D : F) (nz : b≠0) (h : N p a b c*q=N q A B D*p) :
        p ∣ q := by
      refine ⟨C b⁻¹*(N q A B D-(C a*p+C c)*q),?_⟩
      have inv : C b⁻¹*C b=(1:F[X]) := by rw [← C_mul,inv_mul_cancel₀ nz,C_1]
      dsimp only [N] at h ⊢; linear_combination C b⁻¹*h-q*inv
    have pq := eq_of_monic_of_associated pm qm (associated_of_dvd_dvd
      (divides _ _ _ _ _ _ _ _ bn eq) (divides _ _ _ _ _ _ _ _ Bn eq.symm))
    subst q; have e := mul_right_cancel₀ pm.ne_zero eq
    let Z := C (a-A)*p+C (c-D)
    have fact : p*Z=C (B-b) := by
      dsimp only [N] at e; dsimp only [Z]; rw [C_sub,C_sub,C_sub]; linear_combination e
    have z : Z=0 := by
      by_contra nz; have h := congrArg natDegree fact
      rw [natDegree_mul pm.ne_zero nz,natDegree_C] at h; omega
    have bc : B=b := by
      rw [z,mul_zero] at fact
      apply sub_eq_zero.mp; apply C_injective; simpa only [C_0] using fact.symm
    have coeff : a=A := by
      by_contra h; have e' : C (a-A)*p= -C (c-D) := eq_neg_of_add_eq_zero_left z
      have v := congrArg natDegree e'
      rw [natDegree_C_mul (sub_ne_zero.mpr h),natDegree_neg,natDegree_C] at v; omega
    have cd : c=D := by
      dsimp only [Z] at z; rw [coeff,sub_self,C_0,zero_mul,zero_add] at z
      exact sub_eq_zero.mp (C_injective (by simpa only [C_0] using z : C (c-D)=C 0))
    exact ⟨rfl,coeff,bc.symm,cd⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.InformationTheory.ReciprocalLeakEvaluationCalibration
