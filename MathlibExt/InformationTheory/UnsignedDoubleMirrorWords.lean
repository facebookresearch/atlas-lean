/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Squared word contrasts at two unknown mirror centers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation words. The unsigned
reflected-difference experiment and odd-degree rigidity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnsignedDoubleMirrorWords
open Polynomial Finset

/-- **Signed change of a word under reflection about the midpoint $a/2$.** Only the
square of this polynomial is read at a sampled address; neither the input word value
nor the sign of its change is observed. Offsetting the word by a constant has no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations as code symbols. The change
under an unlabelled address reflection is defined here. -/
noncomputable def mirror (p : ℝ[X]) (a : ℝ) := p-p.comp (C a-X)

/-- **Two unknown mirrors calibrate a word of odd degree up to sign and offset.**
Both candidate words have the same specified positive odd degree $d$. Two distinct
mirror parameters are used in the reference. At more than $2d$ common real keys,
compare squared changes for the two named devices. The parameters agree pairwise
and only a common sign and an additive constant remain in the word. Two quadratic
words can match both mirrors with opposite sign choices, without having equal or
opposite differences at all keys up to a constant shift.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation codes. This unsigned
two-reflection inverse, including the parity obstruction, is derived here. -/
theorem calibrate (p q : ℝ[X]) (a b A B : ℝ) (S : Finset ℝ) (d : ℕ) (odd : Odd d)
    (deg : p.natDegree = d ∧ q.natDegree = d) (many : 2 * d < S.card) (sep : a ≠ b) :
    let hit := fun p q a A ↦ ∀ x∈S,((mirror p a).eval x)^2=((mirror q A).eval x)^2
    (hit p q a A ∧ hit p q b B ↔ a=A ∧ b=B ∧ ∃ c : ℝ,q=C c+p ∨ q=C c-p) ∧
      (let u := (C 2*X^2+(X-1)^2 : ℝ[X]); let v := C 2*X^2-(X-1)^2
       (mirror u 0)^2=(mirror v 0)^2 ∧ (mirror u 2)^2=(mirror v 2)^2 ∧
         ¬∃ c : ℝ,v=C c+u ∨ v=C c-u) := by
  intro hit
  have dpos : 0<d := by obtain ⟨k,h⟩ := odd; omega
  have refl (a : ℝ) : (C a-X : ℝ[X]).natDegree=1 ∧ (C a-X : ℝ[X]).leadingCoeff= -1 := by
    rw [show (C a-X : ℝ[X])= -(X-C a) by ring]
    rw [natDegree_neg,leadingCoeff_neg,natDegree_X_sub_C,leadingCoeff_X_sub_C]
    exact ⟨rfl,rfl⟩
  have bounds P a : (mirror P a).natDegree≤P.natDegree := by
    apply (natDegree_sub_le ..).trans; rw [natDegree_comp,(refl a).1,mul_one,max_self]
  have top P a (dp : P.natDegree=d) : (mirror P a).coeff d=2*P.leadingCoeff := by
    dsimp only [mirror]; rw [coeff_sub]
    have g : (P.comp (C a-X)).natDegree=P.natDegree := by rw [natDegree_comp,(refl a).1,mul_one]
    rw [←dp,coeff_natDegree]; conv_lhs => rhs; rw [←g,coeff_natDegree]
    rw [leadingCoeff_comp (by rw [(refl a).1]; decide),(refl a).2,dp,odd.neg_one_pow]; ring
  have evalM P a x : (mirror P a).eval x=P.eval x-P.eval (a-x) := by simp [mirror]
  have period (f : ℝ[X]) (h : ℝ) (nz : h≠0) (eq : ∀ x,f.eval (x+h)=f.eval x) : f=C (f.eval 0) := by
    have e (k : ℕ) : f.eval ((k:ℝ)*h)=f.eval 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,eq,ih]
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (f.natDegree+1) ↦ (i.val:ℝ)*h)
    · intro i j z; exact Fin.ext (by exact_mod_cast mul_right_cancel₀ nz z)
    · intro i; simpa only [eval_C] using e i
    · simp
  have twoAxes (P : ℝ[X]) (u v : ℝ) (diff : u≠v) (s : ℝ) (sign : s*s=1)
      (one : ∀ x : ℝ,P.eval (u-x)=s*P.eval x) (two : ∀ x : ℝ,P.eval (v-x)=s*P.eval x) :
      P=C (P.eval 0) := by
    apply period P (v-u) (sub_ne_zero.mpr diff.symm); intro x
    rw [show x+(v-u)=v-(u-x) by ring,two,one,←mul_assoc,sign,one_mul]
  have non P a (dp : P.natDegree=d) : (mirror P a)≠C ((mirror P a).eval 0) := by
    intro eq; have v := congrArg (fun f : ℝ[X] ↦ f.coeff d) eq
    rw [top _ _ dp,coeff_C,ite_eq_right (by omega),] at v
    have nz : P≠0 := by intro pz; simp [pz] at dp; omega
    exact (mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr nz)) v
  have anti P a x : (mirror P a).eval (a-x)= -(mirror P a).eval x := by rw [evalM,evalM]; ring_nf
  have sameAxis P Q a A (dp : P.natDegree=d)
      (h : mirror P a=mirror Q A ∨ mirror P a= -mirror Q A) : a=A := by
    by_contra ne; apply non P a dp; apply twoAxes (mirror P a) a A ne (-1) (by norm_num)
    · intro x; rw [anti]; ring
    · intro x; rcases h with e|e <;> rw [e] <;> simp only [eval_neg,anti] <;> ring
  have align p q a A (hp : p.natDegree=d) (hq : q.natDegree=d) (h : hit p q a A) :
      mirror p a=mirror q A ∨ mirror p a= -mirror q A := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp; apply eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective (fun i ↦ by simpa using h _ i.2)
    rw [Fintype.card_coe,natDegree_pow,natDegree_pow]; have v := bounds p a; have w := bounds q A
    omega
  constructor
  · constructor
    · rintro ⟨ha,hb⟩; have p1 := align _ _ _ _ deg.1 deg.2 ha
      have p2 := align _ _ _ _ deg.1 deg.2 hb
      obtain rfl := sameAxis _ _ _ _ deg.1 p1; obtain rfl := sameAxis _ _ _ _ deg.1 p2
      have fix (v : ℝ) (k : ℝ) (h : mirror p v=C k*mirror q v) x :
          (p-C k*q).eval (v-x)=1*(p-C k*q).eval x := by
        have z := congrArg (eval x) h; simp only [evalM,eval_mul,eval_C,eval_sub] at z ⊢; linarith
      have common (k l : ℝ) (ea : mirror p a=C k*mirror q a)
          (eb : mirror p b=C l*mirror q b) : k=l := by
        have u := congrArg (fun P : ℝ[X] ↦ P.coeff d) ea
        have v := congrArg (fun P : ℝ[X] ↦ P.coeff d) eb
        simp only [coeff_C_mul,top _ _ deg.1,top _ _ deg.2] at u v
        have nz : q≠0 := by intro z; rw [z,natDegree_zero] at deg; omega
        exact mul_right_cancel₀ (mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr nz))
          (u.symm.trans v)
      rcases p1 with e|e <;> rcases p2 with f|f
      · have u := twoAxes (p-C 1*q) a b sep 1 (by norm_num)
          (fix a 1 (by simpa using e)) (fix b 1 (by simpa using f))
        simp only [C_1,one_mul] at u
        refine ⟨rfl,rfl,-(p-q).eval 0,.inl ?_⟩; rw [C_neg]; linear_combination -u
      · have v := common 1 (-1) (by simpa using e) (by simpa using f); norm_num at v
      · have v := common (-1) 1 (by simpa using e) (by simpa using f); norm_num at v
      · have u := twoAxes (p-C (-1)*q) a b sep 1 (by norm_num)
          (fix a (-1) (by simpa using e)) (fix b (-1) (by simpa using f))
        simp only [C_neg,C_1,neg_one_mul,sub_neg_eq_add] at u
        exact ⟨rfl,rfl,(p+q).eval 0,.inr (by linear_combination u)⟩
    · rintro ⟨rfl,rfl,c,rfl|rfl⟩ <;> constructor <;> intro x hx <;> simp [evalM] <;> ring
  · dsimp only; constructor
    · norm_num [mirror,C_ofNat]; ring
    constructor
    · norm_num [mirror,C_ofNat]; ring
    · rintro ⟨c,h|h⟩ <;>
        have v := congrArg (eval (0:ℝ)) h <;> have w := congrArg (eval (1:ℝ)) h <;>
        norm_num at v w <;> linarith

end MathlibExt.InformationTheory.UnsignedDoubleMirrorWords
