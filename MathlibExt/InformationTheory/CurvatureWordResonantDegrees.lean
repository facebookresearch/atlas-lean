/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Resonance for polynomial curvature symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines words from polynomial evaluations. The curvature
readout and its exact bad-degree criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CurvatureWordResonantDegrees
open Polynomial
variable {F : Type*} [Field F]

private noncomputable def E (p : F[X]) := X*p.derivative
private noncomputable def K (p : F[X]) := E (E p)-E p

/-- **Scaled curvature of an evaluation word.** At a key $x$, take $x^2$ times the
message value times its second derivative minus $x^2$ times its squared first
derivative. No division by a message value is made, so roots are valid sites as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates message polynomials. The curvature observation
on their symbols is defined here. -/
noncomputable def curve (p : F[X]) := X^2*(p*p.derivative.derivative-p.derivative^2)

private theorem form (p : F[X]) : curve p=p*K p-(E p)^2 := by
  simp only [curve,K,E,derivative_mul,derivative_X,one_mul]; ring

private theorem ec (p : F[X]) (i : ℕ) : (E p).coeff i=(i:F)*p.coeff i := by
  cases i with
  | zero => simp [E]
  | succ i => rw [E,coeff_X_mul,coeff_derivative]; push_cast; ring

private theorem kc (p : F[X]) (i : ℕ) : (K p).coeff i=((i:F)^2-i)*p.coeff i := by
  rw [K,coeff_sub,ec,ec]; ring

private theorem eb (p : F[X]) : (E p).natDegree≤p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [ec, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

private theorem kb (p : F[X]) : (K p).natDegree≤p.natDegree :=
  (natDegree_sub_le ..).trans (max_le ((eb _).trans (eb _)) (eb _))

private theorem cb (p : F[X]) : (curve p).natDegree≤p.natDegree+p.natDegree := by
  rw [form,pow_two]; apply (natDegree_sub_le ..).trans; apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (kb p) _)
  · exact natDegree_mul_le.trans (Nat.add_le_add (eb p) (eb p))

/-- **Collisions are possible exactly at a leading-degree resonance.** For monic
messages of positive degree $n$ over a characteristic-zero field, use more than $2n$
distinct keys. If two different messages agree in every curvature symbol, the degree
$k<n$ of their difference satisfies $(n-k)^2=n+k$. Conversely, for every such $k$
the monic messages $X^n+X^k$ and $X^n-X^k$ differ but have the same curvature at all
keys. Here the resonance is an integer condition, not an equality modulo a prime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses ordinary polynomial evaluation words. The curvature
separation test and the resonant pair construction are proved here. -/
theorem resonance [CharZero F] (p q : F[X]) (n : ℕ) (pos : 0 < n) (mp : p.IsMonicOfDegree n)
    (mq : q.IsMonicOfDegree n) (S : Finset F) (many : n + n < S.card) :
    (p≠q → (∀ x∈S,(curve p).eval x=(curve q).eval x) →
      let k := (p-q).natDegree; k<n ∧ ((n:ℤ)-k)^2=(n:ℤ)+k) ∧
      ∀ k<n,((n:ℤ)-k)^2=(n:ℤ)+k →
        let A : F[X] := X^n+X^k; let B : F[X] := X^n-X^k
        A.IsMonicOfDegree n ∧ B.IsMonicOfDegree n ∧ A≠B ∧ curve A=curve B := by
  have linE (x y : F[X]) : E (x+y)=E x+E y := by simp [E,mul_add]
  have linK (x y : F[X]) : K (x+y)=K x+K y := by simp only [K,linE]; abel
  constructor
  · intro ne fit; let D := p-q; let k := D.natDegree
    have lt : k<n := mp.natDegree_sub_lt pos.ne' mq
    have bp : (curve p).natDegree ≤ n+n := (cb p).trans (by rw [mp.natDegree_eq])
    have bq : (curve q).natDegree ≤ n+n := (cb q).trans (by rw [mq.natDegree_eq])
    have id : curve p=curve q := eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : S ↦ (x:F))
      Subtype.val_injective (fun x ↦ fit x x.property) (by simpa using (max_le bp bq).trans_lt many)
    have splitP : p=q+D := by dsimp [D]; ring
    rw [splitP,form,linK,linE,form] at id
    have cross : q*K D+D*K q-(E q*E D+E q*E D) = -curve D := by rw [form]; linear_combination id
    have eq := congrArg (fun t : F[X] ↦ t.coeff (n+k)) cross
    have nq := mq.natDegree_eq; have qtop := ((isMonicOfDegree_iff ..).mp mq).2
    have vanish : (curve D).coeff (n+k) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((cb D).trans_lt (by change k+k<n+k; omega))
    simp only [coeff_sub,coeff_add,coeff_neg,vanish,neg_zero] at eq
    rw [coeff_mul_add_eq_of_natDegree_le nq.le (kb D),mul_comm D (K q),
      coeff_mul_add_eq_of_natDegree_le ((kb q).trans nq.le) le_rfl,
      coeff_mul_add_eq_of_natDegree_le ((eb q).trans nq.le) (eb D),kc,kc,ec,ec,qtop] at eq
    have top : D.coeff k ≠ 0 := by
      rw [show k=D.natDegree by rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr ne)
    have rat : ((n:F)-k)^2=(n:F)+k := by apply mul_right_cancel₀ top; linear_combination eq
    exact ⟨lt,by exact_mod_cast rat⟩
  · intro k lt hz; dsimp only
    have lo : (X^k : F[X]).natDegree<n := by simpa using lt
    have pm := isMonicOfDegree_X_pow F n
    refine ⟨pm.add_right lo,?_,?_,?_⟩
    · have small : (-(X^k : F[X])).natDegree < n := by simpa only [natDegree_neg] using lo
      simpa only [sub_eq_add_neg] using pm.add_right small
    · intro eq; have z : (2:F[X])*X^k=0 := by linear_combination eq
      exact (mul_ne_zero (by norm_num) (pow_ne_zero k X_ne_zero)) z
    · have mon (j : ℕ) : E (X^j : F[X])=C (j:F)*X^j := by
        ext i; rw [ec,coeff_C_mul,coeff_X_pow]; split_ifs with h <;> simp_all
      have monK (j : ℕ) : K (X^j : F[X])=C ((j:F)^2-j)*X^j := by
        ext i; rw [kc,coeff_C_mul,coeff_X_pow]; split_ifs with h <;> simp_all
      have minusE (x y : F[X]) : E (x-y)=E x-E y := by simp [E,mul_sub]
      have minusK (x y : F[X]) : K (x-y)=K x-K y := by simp only [K,minusE]; abel
      have scalar : (C (n:F)-C (k:F))^2=C (n:F)+C (k:F) := by
        have h : ((n:F)-k)^2=(n:F)+k := by exact_mod_cast hz
        simpa only [map_pow,map_sub,map_add] using congrArg (C : F → F[X]) h
      rw [form,form,linK,linE,minusK,minusE,monK,monK,mon,mon]; simp only [map_sub,map_pow]
      linear_combination 2*X^n*X^k*scalar

end MathlibExt.InformationTheory.CurvatureWordResonantDegrees
