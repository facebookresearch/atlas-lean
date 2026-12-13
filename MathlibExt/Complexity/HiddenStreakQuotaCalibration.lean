/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A winner histogram orders the mean waiting times for different hidden run quotas.**
Draw iid labels from a nonempty finite alphabet and stop at the first run of $k+1$ equal draws. Let
$T$ be mean duration. The entry flux into each label's length-one run equals its probability times
the expected number of eligible draws; extensions of such a run give the terminal flux. For a fixed
positive histogram of winning labels, *any* two compatible durations are strictly ordered by their
different quotas (at least three), even if the source changes. Equal duration therefore identifies
the quota and the source. Bounds using the smallest and largest winning shares bound the duration.
At fixed shares the ratio of any two source probabilities also obeys a quota-dependent bound
approaching one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent samples on a finite
alphabet. The hidden consecutive-label quota calibration is proved here. -/
theorem hidden_streak_quota_calibration {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ)
    (win : ∀ i, 0 < w i) :
    let S := fun k (x : ℝ) => ∑ j∈range k,x^j
    let fit := fun (k : ℕ) (p : I → ℝ) T => (∀ i,p i∈Ioo (0:ℝ) 1) ∧ (∑ i,p i)=1 ∧
      ∃ h : I → ℝ,∀ i,h i=p i*(T-h i*S k (p i)) ∧ w i=h i*(p i)^k
    let H := fun (k : ℕ) (x : ℝ) => Nat.rec (motive := fun _ => ℝ) (1/x) (fun _ z => (1+z)/x) k
    (∀ k l p q T U,2≤k → 2≤l → fit k p T → fit l q U →
      (k<l → T<U) ∧ (T=U → k=l ∧ p=q)) ∧
      ∀ k p T,fit k p T →
        (∃ i j,w i*H k (1/(Fintype.card I))≤T ∧ T≤w j*H k (1/(Fintype.card I))) ∧
          ∀ i j,w j*(p i)^(k+1)≤((k:ℝ)+1)*w i*(p j)^(k+1) := by
  classical
  intro S fit H
  have geo k x (px : 0<x) : x^(k+1)*H k x=1+x*S k x := by
    induction k with
    | zero => dsimp [H,S]; field_simp; ring
    | succ k ih =>
      change x^(k+1+1)*((1+H k x)/x)=1+x*S (k+1) x
      have clean : x^(k+1+1)*((1+H k x)/x)=x^(k+1)*(1+H k x) := by rw [pow_succ _ (k+1)]; field_simp
      rw [clean,mul_add,ih]; dsimp only [S]; rw [sum_range_succ,pow_succ]; ring
  have read k p T (ok : fit k p T) i : T=w i*H k (p i) := by
    obtain ⟨pbox,_,h,flow⟩ := ok; obtain ⟨start,stop⟩ := flow i
    have v := geo k _ (pbox i).1; rw [stop]; apply mul_left_cancel₀ (pbox i).1.ne'
    linear_combination -start-(h i)*v
  have pos k x (px : 0<x) : 0<H k x := by
    induction k with
    | zero => exact one_div_pos.mpr px
    | succ k ih => exact div_pos (by linarith only [ih] : 0<1+H k x) px
  have inc x (hx : x∈Ioo (0:ℝ) 1) : StrictMono fun k => H k x := by
    apply strictMono_nat_of_lt_succ; intro k; apply (lt_div_iff₀ hx.1).mpr
    nlinarith only [mul_nonneg (pos k x hx.1).le (sub_nonneg.mpr hx.2.le)]
  have dec k {x y : ℝ} (px : 0<x) (lt : x<y) : H k y<H k x := by
    induction k with
    | zero => exact one_div_lt_one_div_of_lt px lt
    | succ k ih =>
      apply (div_lt_div_iff₀ (px.trans lt) px).mpr
      nlinarith only [mul_lt_mul_of_pos_right ih px,mul_pos (sub_pos.mpr lt)
        (show 0<1+H k x by linarith only [pos k x px])]
  have cmp k {x y : ℝ} (px : 0<x) (le : x≤y) : H k y≤H k x := by
    rcases le.eq_or_lt with rfl|h
    · rfl
    · exact (dec _ px h).le
  have time k l p q T U (s : fit k p T) (t : fit l q U) (lt : k<l) : T<U := by
    have one : ∃ i,q i≤p i := by
      by_contra! no; have bad := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => no i)
      rw [s.2.1,t.2.1] at bad; exact bad.false
    obtain ⟨i,high⟩ := one; rw [read _ _ _ s i,read _ _ _ t i]
    exact mul_lt_mul_of_pos_left ((cmp k (t.1 i).1 high).trans_lt (inc _ (t.1 i) lt)) (win i)
  constructor
  · intro k l p q T U _ _ s t; refine ⟨time _ _ _ _ _ _ s t,?_⟩; rintro rfl
    have size : k=l := by
      rcases lt_trichotomy k l with u|u|u
      · exact ((time _ _ _ _ _ _ s t u).false).elim
      · exact u
      · exact ((time _ _ _ _ _ _ t s u).false).elim
    subst l; refine ⟨rfl,?_⟩; funext i
    have eq := mul_left_cancel₀ (win i).ne' ((read _ _ _ s i).symm.trans (read _ _ _ t i))
    rcases lt_trichotomy (p i) (q i) with e|e|e
    · exact ((dec k (s.1 i).1 e).ne' eq).elim
    · exact e
    · exact ((dec k (t.1 i).1 e).ne eq).elim
  · intro k p T h
    have card : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    let a : ℝ := 1/Fintype.card I; have pA : 0<a := one_div_pos.mpr card
    have norm : (∑ _ : I,a)=1 := by simp [a,nsmul_eq_mul,card.ne']
    have low : ∃ i,p i≤a := by
      by_contra! no; have bad := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => no i)
      rw [norm,h.2.1] at bad; exact bad.false
    have high : ∃ i,a≤p i := by
      by_contra! no; have bad := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => no i)
      rw [h.2.1,norm] at bad; exact bad.false
    obtain ⟨i,lo⟩ := low; obtain ⟨j,hi⟩ := high
    refine ⟨⟨i,j,(mul_le_mul_of_nonneg_left (cmp _ (h.1 i).1 lo) (win i).le).trans_eq
      (read _ _ _ h i).symm,(read _ _ _ h j).le.trans
      (mul_le_mul_of_nonneg_left (cmp _ pA hi) (win j).le)⟩,?_⟩
    have bounds l : 1≤(p l)^(k+1)*H k (p l) ∧ (p l)^(k+1)*H k (p l)≤(k:ℝ)+1 := by
      rw [geo k (p l) (h.1 l).1]
      have non : 0≤S k (p l) := sum_nonneg fun _ _ => pow_nonneg (h.1 l).1.le _
      have up : S k (p l)≤k := by
        have v := sum_le_sum (s := range k) fun j _ =>
          pow_le_one₀ (h.1 l).1.le (h.1 l).2.le (n := j)
        simpa using v
      exact ⟨by linarith only [mul_nonneg (h.1 l).1.le non],
        by linarith only [mul_le_of_le_one_left non (h.1 l).2.le,up]⟩
    intro i j; have bot := mul_le_mul_of_nonneg_left (bounds j).1 (win j).le
    have top := mul_le_mul_of_nonneg_left (bounds i).2 (win i).le
    rw [mul_one,mul_left_comm,←read _ _ _ h j] at bot
    rw [mul_left_comm,←read _ _ _ h i] at top
    exact (mul_le_mul_of_nonneg_right bot (pow_pos (h.1 i).1 _).le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right top (pow_pos (h.1 j).1 (k+1)).le])

end MathlibExt.Probability
