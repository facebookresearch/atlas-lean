/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification from odd bucket-load probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address tables, pp. 64–67; Problem 3.6, frequency moments, pp. 75–76. Vadhan
uses random hash addresses and stream frequencies. The iid bucket-parity readout and complete
ambiguity criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddBucketSignatureInversion
open Finset
variable {I : Type*} [Fintype I]

/-- **Odd occupancy after independent addresses.** Start with even load. A new
key flips a bucket's parity with its fixed address probability, independently of the
earlier addresses. The recurrence gives the marginal chance of an odd final load.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address tables, pp. 64–67; Problem 3.6, frequency moments, pp. 75–76. Vadhan
discusses random bucket tables and stream frequencies. This readout keeps only a single parity
per address. -/
noncomputable def oddLoad (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-a)*oddLoad a n+a*(1-oddLoad a n)

/-- **Identifiability of a bucket law from its parity signature.** For a positive
number of iid keys, compare two categorical address laws. Odd stream length determines
all bucket probabilities from the individual odd-load probabilities. At even length the
only additional possibility is an exchange of the masses on two buckets supporting the
entire law, including the case of different concentrated singletons. No joint distribution
of the parity bits is required; length zero is excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address tables, pp. 64–67; Problem 3.6, frequency moments, pp. 75–76. Vadhan
uses random hash functions and frequencies. The inverse problem for odd-load marginals under
independent addresses is proved here. -/
theorem identify (p q : I → ℝ) (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) (n : ℕ) (hn : 0 < n) :
    let swapped := ∃ a b : I,a≠b ∧ q a=p b ∧ q b=p a ∧
      ∀ i,i≠a → i≠b → p i=0 ∧ q i=0
    (∀ a,1-2*oddLoad a n=(1-2*a)^n) ∧
      ((∀ i,oddLoad (p i) n=oddLoad (q i) n) ↔ p=q ∨ Even n ∧ swapped) := by
  classical
  intro swapped
  have form a k : 1-2*oddLoad a k=(1-2*a)^k := by
    induction k with
    | zero => simp [oddLoad]
    | succ k ih => rw [pow_succ,← ih]; simp only [oddLoad]; ring
  refine ⟨fun a ↦ form a n,?_⟩; constructor
  · intro obs; have power i : (1-2*p i)^n=(1-2*q i)^n := by rw [← form,← form,obs]
    by_cases odd : Odd n
    · left; funext i; linarith [odd.pow_injective (power i)]
    by_cases eq : p=q; · exact Or.inl eq
    right; refine ⟨Nat.not_odd_iff_even.mp odd,?_⟩
    have either i : p i=q i ∨ p i+q i=1 := by
      have absEq := congrArg abs (power i); simp only [abs_pow] at absEq
      have ab := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn.ne').mp absEq
      rcases abs_eq_abs.mp ab with h|h <;> first | left; linarith | right; linarith
    have plus : ∃ a,p a>q a := by
      by_contra! no; apply eq; funext i; exact le_antisymm (no i) (by
        by_contra! bad; have lt := sum_lt_sum (fun j _ ↦ no j) ⟨i,mem_univ _,bad⟩; linarith)
    have minus : ∃ b,p b<q b := by
      by_contra! no; apply eq; funext i; exact le_antisymm (by
        by_contra! bad; have lt := sum_lt_sum (fun j _ ↦ no j) ⟨i,mem_univ _,bad⟩; linarith) (no i)
    obtain ⟨a,ha⟩ := plus; obtain ⟨b,hb⟩ := minus; have ne : a≠b := by rintro rfl; linarith
    have ca := (either a).resolve_left ha.ne'; have cb := (either b).resolve_left hb.ne
    have pair (f : I → ℝ) (nn : ∀ i,0≤f i) (unit : (∑ i,f i)=1) : f a+f b≤1 := by
      rw [← unit]; calc _ = ∑ i ∈ {a,b},f i := by simp [ne]
                        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ nn i)
    have pa := pair p np sp; have qa := pair q nq sq
    refine ⟨a,b,ne,by linarith,by linarith,?_⟩; intro i na nb
    have triple (f : I → ℝ) (nn : ∀ i,0≤f i) (unit : (∑ i,f i)=1) : f i+f a+f b≤1 := by
      rw [← unit]; calc _ = ∑ j ∈ {i,a,b},f j := by simp [ne,na,nb,add_assoc]
                        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ nn j)
    exact ⟨by linarith [triple p np sp,np i],by linarith [triple q nq sq,nq i]⟩
  · rintro (rfl|⟨ev,a,b,ne,qa,qb,rest⟩) i; · rfl
    have sum : p a+p b=1 := by
      rw [← sp]; symm; rw [← sum_filter_add_sum_filter_not univ (fun j ↦ j=a ∨ j=b)]
      have set : univ.filter (fun j ↦ j=a ∨ j=b)={a,b} := by ext; simp
      have van : (∑ j ∈ univ.filter (fun j ↦ ¬(j=a ∨ j=b)),p j)=0 := by
        apply sum_eq_zero; intro j hj; have h := (mem_filter.mp hj).2
        exact (rest j (fun e ↦ h (Or.inl e)) (fun e ↦ h (Or.inr e))).1
      rw [set,van]; simp [ne]
    suffices h : (1-2*p i)^n=(1-2*q i)^n by rw [← form,← form] at h; linarith
    by_cases ia : i=a
    · subst i; rw [qa,show 1-2*p b= -(1-2*p a) by linarith,ev.neg_pow]
    by_cases ib : i=b
    · subst i; rw [qb,show 1-2*p a= -(1-2*p b) by linarith,ev.neg_pow]
    rw [(rest i ia ib).1,(rest i ia ib).2]

end MathlibExt.Combinatorics.OddBucketSignatureInversion
