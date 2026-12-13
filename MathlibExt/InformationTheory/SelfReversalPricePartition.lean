/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weighted self-reversal bills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The inverse problem for self-reversal of unknown words with positive site prices is derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SelfReversalPricePartition

/-- **Disagreement charge for reversing a subword of length $k$ starting at $l$.**
Matching mirrored endpoints cost nothing; unlike endpoints each pay their own site
price. Removing the two endpoints leaves the same experiment on the inner subword.
A middle site is never charged. This uses no chosen reference word or alphabet order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The positively priced self-reversal measurement is defined here. -/
def bill {A : Type*} [DecidableEq A] (x : ℕ → A) (w : ℕ → ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => bill x w (l+1) k+(if x l=x (l+k+1) then 0 else w l+w (l+k+1))

/-- **Interval self-reversals expose the letter partition and its entire price ambiguity.**
For two finite word prefixes, possibly on different alphabets, let each site price
be strictly positive. Equal bills on every interval are equivalent to equal partitions
of sites by letter and equal price sums across unequal letters. With two differently
labelled anchors, a price difference is a single class-opposed shift. If any site has
a third letter the shift is zero. For one letter the pair-sum condition is vacuous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses the fraction of disagreeing coordinates for relative
distance. The partition and price reconstruction from weighted self-reversals is derived here. -/
theorem fibers {A B : Type*} [DecidableEq A] [DecidableEq B] (n : ℕ) (x : ℕ → A) (y : ℕ → B)
    (w v : ℕ → ℝ) (pos : ∀ i < n, 0 < w i ∧ 0 < v i) :
    let obs := ∀ l k,l+k≤n → bill x w l k=bill y v l k
    let part := ∀ i<n,∀ j<n,(x i=x j ↔ y i=y j)
    let links := ∀ i<n,∀ j<n,x i≠x j → w i+w j=v i+v j
    (obs ↔ part ∧ links) ∧ ∀ a<n,∀ b<n,x a≠x b → (obs ↔ part ∧ ∃ t : ℝ,
      (∀ i<n,v i=w i+(if x i=x a then t else -t)) ∧ (∀ i<n,x i≠x a → x i≠x b → t=0)) := by
  intro obs part links
  have peel (h : obs) i j (hi : i<n) (hj : j<n) (lt : i<j) :
      (if x i=x j then (0:ℝ) else w i+w j)=(if y i=y j then 0 else v i+v j) := by
    let k := j-i-1; have e := h i (k+2) (by dsimp [k]; omega)
    have f := h (i+1) k (by dsimp [k]; omega)
    rw [bill,bill,f,show i+k+1=j by dsimp [k]; omega] at e; exact add_left_cancel e
  have raw (h : obs) i j (hi : i<n) (hj : j<n) :
      (if x i=x j then (0:ℝ) else w i+w j)=(if y i=y j then 0 else v i+v j) := by
    rcases lt_trichotomy i j with l|rfl|l
    · exact peel h i j hi hj l
    · simp
    · have e := peel h j i hj hi l
      by_cases u : x i=x j <;> by_cases z : y i=y j
      · rw [ite_eq_left u,ite_eq_left z]
      · rw [ite_eq_left u,ite_eq_right z,add_comm]
        rw [ite_eq_left u.symm,ite_eq_right (Ne.symm z)] at e
        exact e
      · rw [ite_eq_right u,ite_eq_left z,add_comm]
        rw [ite_eq_right (Ne.symm u),ite_eq_left z.symm] at e
        exact e
      · rw [ite_eq_right u,ite_eq_right z,add_comm (w i),add_comm (v i)]
        rw [ite_eq_right (Ne.symm u),ite_eq_right (Ne.symm z)] at e; exact e
  have eqv : obs ↔ part ∧ links := by
    constructor
    · intro h; constructor
      · intro i hi j hj; have k := raw h i j hi hj
        split_ifs at k <;> first | tauto | exfalso
        all_goals linarith [(pos i hi).1,(pos i hi).2,(pos j hj).1,(pos j hj).2]
      · intro i hi j hj ne; have k := raw h i j hi hj
        split_ifs at k <;> first | contradiction | exact k | linarith [(pos i hi).1,(pos j hj).1]
    · rintro ⟨pr,cost⟩ l k; induction k using Nat.twoStepInduction generalizing l with
      | zero => intro _; rfl
      | one => intro _; rfl
      | more k ih _ =>
        intro bound; rw [bill,bill,ih (l+1) (by omega)]
        have e := pr l (by omega) (l+k+1) (by omega)
        by_cases h : x l=x (l+k+1)
        · rw [ite_eq_left h,ite_eq_left (e.mp h)]
        · rw [ite_eq_right h,ite_eq_right (fun z ↦ h (e.mpr z)),
            cost l (by omega) (l+k+1) (by omega) h]
  refine ⟨eqv,?_⟩; intro a ha b hb ab; rw [eqv]; constructor
  · rintro ⟨pr,cost⟩; let t := v a-w a; have edge := cost a ha b hb ab
    have val i (hi : i<n) : v i=w i+(if x i=x a then t else -t) := by
      by_cases e : x i=x a
      · rw [ite_eq_left e]; have f := cost i hi b hb (e ▸ ab); dsimp [t]; linarith
      · rw [ite_eq_right e]; have f := cost i hi a ha e; dsimp [t]; linarith
    refine ⟨pr,t,val,?_⟩; intro i hi p q; have f := val i hi; rw [ite_eq_right p] at f
    have k := cost i hi b hb q; dsimp [t] at *; linarith
  · rintro ⟨pr,t,val,third⟩; refine ⟨pr,?_⟩; intro i hi j hj ne
    have u := val i hi; have z := val j hj
    by_cases p : x i=x a <;> by_cases q : x j=x a <;> simp [p,q] at u z
    · exact (ne (p.trans q.symm)).elim
    · linarith
    · linarith
    · have h : t=0 := by
        by_cases e : x i=x b
        · exact third j hj q (fun eq ↦ ne (e.trans eq.symm))
        · exact third i hi p e
      linarith

end MathlibExt.InformationTheory.SelfReversalPricePartition
