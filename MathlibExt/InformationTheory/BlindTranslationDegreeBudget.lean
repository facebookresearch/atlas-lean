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
# Blind translation groups of polynomial readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes univariate evaluation at field sites. The shift
ambiguity of a pair of polynomial readouts and the budget for realizing it are local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.BlindTranslationDegreeBudget

open Polynomial Finset
variable {F : Type*} [Field F]

/-- **A blind displacement for a polynomial readout pair.**
At displacement $h$, the determinant of the two polynomial rows at $X$ and $X+h$
vanishes identically. It is not enough for the determinant to vanish at a single
sampled site; the test here is the polynomial identity itself, so poles cause no division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomials at field sites. The two-point
identity is defined here. -/
def blind (P Q : F[X]) (h : F) : Prop := P*taylor h Q = Q*taylor h P

private noncomputable def orbit (S : Finset F) : F[X] := ∏ a ∈ S, (X-C a)

private theorem mon (S : Finset F) : (orbit S).Monic := monic_prod_X_sub_C id S
private theorem deg (S : Finset F) : (orbit S).natDegree = S.card := by
  unfold orbit; rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C i)]; simp
private theorem roots (S : Finset F) (x : F) : (orbit S).eval x = 0 ↔ x ∈ S := by
  simp [orbit,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

private theorem divides (S : Finset F) (P : F[X]) (zero : ∀ x ∈ S, P.eval x = 0) : orbit S ∣ P := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ ne; exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
  · intro a ha; exact dvd_iff_isRoot.mpr (zero _ ha)

private theorem rot {S : Finset F} (add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {h : F} (hh : h ∈ S) :
    taylor h (orbit S) = orbit S := by
  symm; apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · apply divides; intro a m; rw [taylor_eval]; exact (roots S _).2 (add _ m _ hh)
  · rw [natDegree_taylor]
  · rw [leadingCoeff_taylor]

private theorem fixes {P Q : F[X]} (cop : IsCoprime P Q) {h : F} (eq : blind P Q h) :
    taylor h P = P ∧ taylor h Q = Q := by
  change P*taylor h Q = Q*taylor h P at eq
  constructor
  · symm; apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · apply cop.dvd_of_dvd_mul_left; rw [← eq]; exact dvd_mul_right _ _
    · rw [natDegree_taylor]
    · rw [leadingCoeff_taylor]
  · symm; apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · apply cop.symm.dvd_of_dvd_mul_left; rw [eq]; exact dvd_mul_right _ _
    · rw [natDegree_taylor]
    · rw [leadingCoeff_taylor]

private theorem period_degree (S : Finset F) (nz : 0 ∈ S) (add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (P : F[X]) (inv : ∀ h ∈ S, taylor h P = P) : S.card ∣ P.natDegree := by
  generalize h : P.natDegree = n at *
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases z : n = 0
    · rw [z]; exact dvd_zero _
    · let c := P.eval 0
      obtain ⟨Q,e⟩ := divides S (P-C c) (by
        intro b mb; have h' := congrArg (eval 0) (inv b mb)
        simpa [c,eval_sub,taylor_eval] using sub_eq_zero.mpr (by
          simpa only [taylor_eval,zero_add] using h' : P.eval b = P.eval 0))
      have pn : P-C c ≠ 0 := by
        intro hz; have d := congrArg natDegree hz; simp [natDegree_sub_C,h,z] at d
      have qn : Q ≠ 0 := fun hq ↦ pn (by simpa [hq] using e)
      have sizes := congrArg natDegree e
      rw [natDegree_sub_C,h,natDegree_mul (mon S).ne_zero qn,deg] at sizes
      have lt : Q.natDegree < n := by have pos := card_pos.mpr ⟨0,nz⟩; omega
      have qi (b : F) (hb : b ∈ S) : taylor b Q = Q := by
        have t := congrArg (taylor b) e
        rw [map_sub, taylor_C, inv b hb, taylor_mul, rot add hb, e] at t
        exact mul_left_cancel₀ (mon S).ne_zero t.symm
      rw [sizes]; exact dvd_add (dvd_refl _) (ih Q.natDegree lt Q qi rfl)

/-- **Degree divisibility is exactly the budget for a prescribed blind translation group.**
In a field, take a finite set $S$ of at least two distinct displacements, containing
zero and closed under addition. Fix positive numerator and denominator degrees $m,n$.
A coprime polynomial pair of exactly those degrees has blind displacements precisely
$S$ if and only if $|S|$ divides both degrees. No closure of the ambient field or
primality of the set size is assumed. The characteristic-zero singleton case is excluded.
The proof does not need the two-element minimum or positivity of the denominator degree;
they specify the nontrivial translation and readout regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines evaluation codes over finite fields. The complete
blind-shift realization and the degree restriction are proved here. -/
theorem budget (S : Finset F) (_two : 2 ≤ S.card) (zero : 0 ∈ S)
    (add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (m n : ℕ) (pm : 0 < m) (_pn : 0 < n) :
    (∃ P Q : F[X], IsCoprime P Q ∧ P.natDegree=m ∧ Q.natDegree=n ∧
      ∀ h : F, blind P Q h ↔ h ∈ S) ↔ S.card ∣ m ∧ S.card ∣ n := by
  constructor
  · rintro ⟨P,Q,cop,rfl,rfl,tests⟩
    exact ⟨period_degree S zero add P (fun h hh ↦ (fixes cop ((tests h).2 hh)).1),
      period_degree S zero add Q (fun h hh ↦ (fixes cop ((tests h).2 hh)).2)⟩
  · rintro ⟨⟨u,mu⟩,⟨v,nv⟩⟩; let V := orbit S
    have pos : 0 < u := by
      by_contra! a
      have e : u = 0 := by omega
      rw [e,mul_zero] at mu; omega
    have cop : IsCoprime V (V-C 1) := ⟨1,-1,by simp⟩
    refine ⟨V^u,(V-C 1)^v,cop.pow,?_,?_,?_⟩
    · rw [natDegree_pow,deg,mu,Nat.mul_comm]
    · rw [natDegree_pow,natDegree_sub_C,deg,nv,Nat.mul_comm]
    · intro h; constructor
      · intro eq; have same := (fixes cop.pow eq).1; have read := congrArg (eval 0) same
        rw [taylor_eval,zero_add,eval_pow,eval_pow,(roots S 0).2 zero,zero_pow pos.ne'] at read
        exact (roots S h).1 ((pow_eq_zero_iff pos.ne').1 read)
      · intro hh; have stay : taylor h V = V := rot add hh
        unfold blind; rw [taylor_pow,taylor_pow,map_sub,taylor_C,stay,mul_comm]

end MathlibExt.InformationTheory.BlindTranslationDegreeBudget
