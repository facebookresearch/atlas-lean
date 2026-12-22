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
# Unlabelled energy and skew of polynomial words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by evaluations. The two invariant
readouts and the global ensemble reconstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnsignedSkewPolynomialEnsembles
open Polynomial Finset

/-- **The unlabelled multiset of three polynomial words, including repeated words.**
When their sum vanishes the second elementary coefficient is determined by energy,
and the product is a signed measure of their asymmetry about the origin.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluation words. This
three-message ensemble with local labels erased is defined here. -/
def ensemble (a b c : ℝ[X]) : Multiset ℝ[X] := {a,b,c}

/-- **Energy and unsigned skew at separate keys force one global signed matching.**
Both triples have degree at most $d$ and are centered as polynomial identities.
On more than $2d$ real keys compare sums of squares. On a possibly different set
of more than $6d$ keys compare squared triple products. The entire triples agree
as multisets of polynomial words, either directly or after negating every word;
conversely either matching preserves the data. No separated-root assumption or
anchor with nonzero skew is needed, including for repeated or identically zero words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs words from polynomial evaluations. The
recovery of the unlabelled centered triple with no sign supplied at either set is derived here.
-/
theorem recover (a b c A B Cc : ℝ[X]) (d : ℕ) (S T : Finset ℝ)
    (deg : a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ c.natDegree ≤ d ∧ A.natDegree ≤ d ∧
      B.natDegree ≤ d ∧ Cc.natDegree ≤ d) (sites : 2 * d < S.card ∧ 6 * d < T.card)
    (zero : a + b + c = 0 ∧ A + B + Cc = 0) :
    ((∀ x∈S,(a.eval x)^2+(b.eval x)^2+(c.eval x)^2=(A.eval x)^2+(B.eval x)^2+(Cc.eval x)^2) ∧
      ∀ x∈T,((a.eval x)*(b.eval x)*(c.eval x))^2=((A.eval x)*(B.eval x)*(Cc.eval x))^2) ↔
      ensemble A B Cc=ensemble a b c ∨ ensemble A B Cc=ensemble (-a) (-b) (-c) := by
  classical
  obtain ⟨ha,hb,hc,hA,hB,hC⟩ := deg
  have en (p q r : ℝ[X]) (hp : p.natDegree≤d) (hq : q.natDegree≤d) (hr : r.natDegree≤d) :
      (p^2+q^2+r^2).natDegree≤2*d := by
    apply (natDegree_add_le ..).trans; apply max_le
    · apply (natDegree_add_le ..).trans
      apply max_le <;> apply (natDegree_pow_le ..).trans <;> omega
    · apply (natDegree_pow_le ..).trans; omega
  have sk (p q r : ℝ[X]) (hp : p.natDegree≤d) (hq : q.natDegree≤d) (hr : r.natDegree≤d) :
      ((p*q*r)^2).natDegree≤6*d := by
    have v : (p*q).natDegree≤p.natDegree+q.natDegree := natDegree_mul_le ..
    have w : (p*q*r).natDegree≤(p*q).natDegree+r.natDegree := natDegree_mul_le ..
    apply (natDegree_pow_le ..).trans; omega
  have identify (p q r P Q R : ℝ[X]) (h : p+q+r=0) (H : P+Q+R=0)
      (E : P^2+Q^2+R^2=p^2+q^2+r^2) (Z : P*Q*R=p*q*r) : ensemble P Q R=ensemble p q r := by
    have e : P*Q+P*R+Q*R=p*q+p*r+q*r := by
      have t : 2*(P*Q+P*R+Q*R-(p*q+p*r+q*r))=0 := by
        linear_combination (P+Q+R)*H-(p+q+r)*h-E
      exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by norm_num))
    have poly (x y z : ℝ[X]) : ((ensemble x y z).map (fun f ↦ X-Polynomial.C f)).prod=
        X^3-Polynomial.C (x+y+z)*X^2+Polynomial.C (x*y+x*z+y*z)*X-Polynomial.C (x*y*z) := by
      simp [ensemble]; ring
    have t : ((ensemble P Q R).map (fun f ↦ X-Polynomial.C f)).prod=
        ((ensemble p q r).map (fun f ↦ X-Polynomial.C f)).prod := by rw [poly,poly,H,h,e,Z]
    simpa only [roots_multiset_prod_X_sub_C] using congrArg roots t
  have moment (p q r P Q R : ℝ[X]) (H : ensemble P Q R=ensemble p q r) :
      P^2+Q^2+R^2=p^2+q^2+r^2 ∧ P*Q*R=p*q*r := by
    have f := congrArg (fun z : Multiset ℝ[X] ↦ (z.map (fun i ↦ i^2)).sum) H
    have t := congrArg Multiset.prod H
    simpa [ensemble,add_assoc,mul_assoc] using And.intro f t
  constructor
  · rintro ⟨e,s⟩
    have E : a^2+b^2+c^2=A^2+B^2+Cc^2 := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective
      · intro i; simpa only [eval_add,eval_pow] using e _ i.2
      · rw [Fintype.card_coe]
        exact lt_of_le_of_lt (max_le (en _ _ _ ha hb hc) (en _ _ _ hA hB hC)) sites.1
    have Z : (a*b*c)^2=(A*B*Cc)^2 := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : T ↦ (i:ℝ)) Subtype.val_injective
      · intro i; simpa only [eval_mul,eval_pow] using s _ i.2
      · rw [Fintype.card_coe]
        exact lt_of_le_of_lt (max_le (sk _ _ _ ha hb hc) (sk _ _ _ hA hB hC)) sites.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp Z.symm with z|z
    · exact .inl (identify _ _ _ _ _ _ zero.1 zero.2 E.symm z)
    · apply Or.inr; refine identify _ _ _ _ _ _ ?_ zero.2 ?_ ?_
      · linear_combination -zero.1
      · simpa only [neg_sq] using E.symm
      · simpa using z
  · intro h; have v : A^2+B^2+Cc^2=a^2+b^2+c^2 ∧ (A*B*Cc)^2=(a*b*c)^2 := by
      rcases h with h|h <;> obtain ⟨e,t⟩ := moment _ _ _ _ _ _ h <;>
        rw [e,t] <;> constructor <;> ring
    constructor
    · intro x _; simpa only [eval_add,eval_pow] using congrArg (eval x) v.1.symm
    · intro x _; simpa only [eval_mul,eval_pow] using congrArg (eval x) v.2.symm

end MathlibExt.InformationTheory.UnsignedSkewPolynomialEnsembles
