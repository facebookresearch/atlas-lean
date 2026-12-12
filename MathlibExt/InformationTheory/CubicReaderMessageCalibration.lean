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
# Polynomial words through an unknown monic cubic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial messages evaluated on field elements. The
simultaneous blind cubic calibration is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CubicReaderMessageCalibration
open Polynomial
variable {F : Type*} [Field F] [CharZero F]

/-- **Symbol returned by a monic cubic reader.** At a key $x$ the reader applies a
fixed cubic with the three supplied lower coefficients to the message value $p(x)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by its evaluations. The cubic
response model is defined here. -/
def symbol (p : F[X]) (a b c x : F) := (p.eval x)^3+a*(p.eval x)^2+b*p.eval x+c

/-- **Blind monic cubic readout identifies a normalized evaluation word.** In a field
of characteristic zero, let two candidate messages be monic of the same strictly
positive degree and vanish at zero. If their monic cubic readers agree on more than
three times the message degree many different keys, then both the messages and all
three lower readout coefficients agree. The constant-term normalization excludes
translation between the inner message and its reader.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. Simultaneous
identification of the inner message and outer cubic is proved here. -/
theorem identify (p q : F[X]) (a b c A B D : F) (pm : p.Monic) (qm : q.Monic)
    (pos : 0 < p.natDegree) (eqd : q.natDegree = p.natDegree) (pz : p.eval 0 = 0)
    (qz : q.eval 0 = 0) (S : Finset F) (many : 3 * p.natDegree < S.card) :
    (∀ x∈S,symbol p a b c x=symbol q A B D x) ↔ p=q ∧ a=A ∧ b=B ∧ c=D := by
  let d := p.natDegree
  let read := fun (P : F[X]) (a b c : F) ↦ P^3+C a*P^2+C b*P+C c
  have deg P a b c (h : P.natDegree=d) : (read P a b c).natDegree ≤ 3*d := by
    dsimp only [read]; apply (natDegree_add_le ..).trans; apply max_le _ (by simp)
    apply (natDegree_add_le ..).trans; apply max_le _ ((natDegree_C_mul_le ..).trans (by omega))
    apply (natDegree_add_le ..).trans; rw [natDegree_pow]; apply max_le (by omega)
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_pow,h]; omega)
  constructor
  · intro fit; have obs : read p a b c=read q A B D := eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun x : S ↦ (x:F)) Subtype.val_injective
        (fun x ↦ by simpa [read,symbol] using fit x x.property)
        (by simpa using (max_le (deg p a b c rfl) (deg q A B D eqd)).trans_lt many)
    let u := p+C (a/3); let v := q+C (A/3)
    have du : u.natDegree=d := natDegree_add_C
    have dv : v.natDegree=d := natDegree_add_C.trans eqd
    have top (r : F[X]) (mon : r.Monic) (h : r.natDegree=d) (z : F) : (r+C z).coeff d=1 := by
      have l : (C z).natDegree<d := by simp [d,pos]
      rw [coeff_add,coeff_eq_zero_of_natDegree_lt l,add_zero,← h,mon.coeff_natDegree]
    have cu : u.coeff d=1 := top p pm rfl _; have cv : v.coeff d=1 := top q qm eqd _
    let W := u*u+u*v+v*v
    have cw : W.coeff (d+d)=3 := by
      simp only [W,coeff_add,coeff_mul_add_eq_of_natDegree_le du.le du.le,
        coeff_mul_add_eq_of_natDegree_le du.le dv.le,
        coeff_mul_add_eq_of_natDegree_le dv.le dv.le,cu,cv]; norm_num
    have high : d<W.natDegree := lt_of_lt_of_le (by dsimp [d]; omega : d<d+d)
      (le_natDegree_of_ne_zero (by rw [cw]; norm_num))
    have en (r : F[X]) (a b c : F) : read r a b c=(r+C (a/3))^3+
        (C b-3*C (a/3)^2)*r+(C c-C (a/3)^3) := by
      have e : 3*C (a/3)=(C a : F[X]) := by rw [← C_ofNat 3,← C_mul]; congr 1; ring
      dsimp only [read]; linear_combination -r^2*e
    have orig := obs
    rw [en,en] at obs
    let E := fun (a b c : F) (r : F[X]) ↦ C (b-3*(a/3)^2)*r+C (c-(a/3)^3)
    have bd (a b c : F) r (h : r.natDegree=d) : (E a b c r).natDegree≤d :=
      (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.le)
        (by rw [natDegree_C]; exact Nat.zero_le _))
    have cross : (u-v)*W=E A B D q-E a b c p := by
      dsimp only [u,v,W,E]; simp only [C_sub,C_mul,C_pow,C_ofNat]; linear_combination obs
    have uv : u=v := by
      by_contra h; have hdeg := congrArg natDegree cross
      have wn : W≠0 := by intro z; rw [z,natDegree_zero] at high; omega
      rw [natDegree_mul (sub_ne_zero.mpr h) wn] at hdeg
      have lo := (natDegree_sub_le ..).trans (max_le (bd A B D q eqd) (bd a b c p rfl)); omega
    have same := congrArg (Polynomial.eval 0) uv
    have aA : a=A := by simpa [u,v,pz,qz] using same
    subst A; have pq : p=q := add_right_cancel uv; subst q
    have last : c=D := by simpa [read,pz] using congrArg (Polynomial.eval 0) orig
    subst D
    have gain : (C b-C B)*p=0 := by dsimp only [read] at orig; linear_combination orig
    have e := (mul_eq_zero.mp gain).resolve_right pm.ne_zero
    exact ⟨rfl,rfl,C_injective (sub_eq_zero.mp e),rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.InformationTheory.CubicReaderMessageCalibration
