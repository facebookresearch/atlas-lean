/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Common stocking signals and synchronized ties -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SharedStockTieCost
open Finset

/-- **Surplus lost by a collection of stocking decisions.** At the common public
signal $p$, store $i$ gains $p-t_i$ by stocking one unit instead of none. The
benchmark lets each store pick its better action. The loss sums the benchmark gains
less the actual gains of the stores in the stocking set. Ties carry no local loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares returns
on alternative actions. The common signal and stocking restrictions are specified here. -/
def loss {I : Type*} [Fintype I] (t : I → ℝ) (p : ℝ) (s : Finset I) :=
  (∑ i, max 0 (p - t i))-∑ i ∈ s, (p - t i)

/-- **Coordination at the common stocking cutoff changes worst lost surplus.**
For a finite nonempty market take arbitrary real break-even signals and a common
real cutoff $x$. No store stocks below it and all stock above it. At the cutoff
consider two protocols: all stores must take the same action, or each may choose
independently. Write $P$ for the sum of positive local gains at $x$ and $Q$ for the
sum of local losses from stocking there. The greatest total loss over all signals
and allowed decisions is $\max(P,Q)$ under synchronization and $P+Q$ without it.
The synchronized loss is minimized at the arithmetic mean of the break-even signals.
With $k≥2$ stores indifferent at zero and one indifferent at one, the synchronized
cutoff is uniquely $1/(k+1)$ whereas the independent-tie loss is uniquely minimized
at zero. All comparisons use the same local first-best benchmark.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
choices. The sharp losses and cutoff comparisons are obtained here. -/
theorem protocols {I : Type*} [Fintype I] [Nonempty I] (t : I → ℝ) :
    let P := fun x => ∑ i, max 0 (x - t i); let Q := fun x => ∑ i, max 0 (t i - x)
    let mean := (∑ i, t i) / Fintype.card I
    let err := fun x together => {v : ℝ | ∃ p s, (p<x → s=∅) ∧ (x<p → s=univ) ∧
      (together=true → s=∅ ∨ s=univ) ∧ loss t p s=v}
    (∀ x, IsGreatest (err x true) (max (P x) (Q x)) ∧ IsGreatest (err x false) (P x + Q x)) ∧
      (∀ x, max (P mean) (Q mean)≤max (P x) (Q x)) ∧
      ∀ k : ℕ, 2≤k → let a := fun x : ℝ => (k : ℝ) * max 0 x + max 0 (x - 1)
        let b := fun x : ℝ => (k : ℝ) * max 0 (-x) + max 0 (1 - x); let m := 1 / ((k : ℝ) + 1)
        ∀ x : ℝ, (max (a m) (b m)≤max (a x) (b x) ∧ (max (a x) (b x)=max (a m) (b m) ↔ x=m)) ∧
          (a 0 + b 0≤a x + b x ∧ (a x + b x=a 0 + b 0 ↔ x=0)) := by
  classical
  intro P Q mean err
  have id (z : ℝ) : max 0 z - z=max 0 (-z) := by
    rcases le_total 0 z with l|h <;> simp [max_def] <;> split_ifs <;> linarith
  have nil p : loss t p ∅=P p := by simp [loss, P]
  have full p : loss t p univ=Q p := by
    dsimp [loss, Q]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    simpa using id (p - t i)
  have pm {u v : ℝ} (h : u≤v) : P u≤P v := sum_le_sum fun i _ => max_le_max_left _ (by linarith)
  have qm {u v : ℝ} (h : u≤v) : Q v≤Q u := sum_le_sum fun i _ => max_le_max_left _ (by linarith)
  have pn x : 0≤P x := sum_nonneg fun _ _ => le_max_left ..
  have qn x : 0≤Q x := sum_nonneg fun _ _ => le_max_left ..
  have worst x s : loss t x s≤P x + Q x := by
    have one : -(∑ i ∈ s, (x - t i))≤∑ i ∈ s, max 0 (t i - x) := by
      rw [← sum_neg_distrib]; apply sum_le_sum; intro i _
      simpa only [neg_sub] using le_max_right 0 (t i - x)
    have two : (∑ i ∈ s, max 0 (t i - x))≤Q x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left ..)
    change P x - _≤_; linarith only [one, two]
  have realized x : ∃ s, loss t x s=P x + Q x := by
    let s := univ.filter (fun i => x<t i); refine ⟨s, ?_⟩
    have neg : (∑ i ∈ s, (x - t i))= -Q x := by
      dsimp [s, Q]; rw [sum_filter,← sum_neg_distrib]; apply sum_congr rfl; intro i _
      split_ifs with e
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith), neg_zero]
    change P x - _=P x + Q x; rw [neg]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro x; constructor
    · constructor
      · rcases le_total (P x) (Q x) with l|r
        · exact ⟨x, univ, by simp, by simp, fun _ => Or.inr rfl, by rw [full, max_eq_right l]⟩
        · exact ⟨x,∅, by simp, by simp, fun _ => Or.inl rfl, by rw [nil, max_eq_left r]⟩
      · rintro y ⟨p, s, lo, hi, c, rfl⟩; rcases lt_trichotomy p x with l|rfl|r
        · rw [lo l, nil]; exact (pm l.le).trans (le_max_left ..)
        · rcases c rfl with rfl|rfl <;> simp [nil, full]
        · rw [hi r, full]; exact (qm r.le).trans (le_max_right ..)
    · constructor
      · obtain ⟨s, h⟩ := realized x; exact ⟨x, s, by simp, by simp, by simp, h⟩
      · rintro y ⟨p, s, lo, hi, _, rfl⟩; rcases lt_trichotomy p x with l|rfl|r
        · rw [lo l, nil]; linarith only [pm l.le, qn x]
        · exact worst _ s
        · rw [hi r, full]; linarith only [qm r.le, pn x]
  · intro x; have card : (Fintype.card I : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have eq := full mean; change P mean - (∑ i, (mean - t i))=Q mean at eq
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at eq
    have mul : (Fintype.card I : ℝ) * mean=∑ i, t i := mul_div_cancel₀ _ card
    rw [mul, sub_self, sub_zero] at eq; rw [max_eq_left eq.ge]
    rcases le_total x mean with l|r
    · rw [eq]; exact (qm l).trans (le_max_right ..)
    · exact (pm r).trans (le_max_left ..)
  · intro k hk a b m x; have kk : (2 : ℝ)≤k := by exact_mod_cast hk
    have z : 0<m ∧ m<1 := ⟨by dsimp [m]; positivity,
      by dsimp [m]; apply (div_lt_one (by positivity)).2; linarith⟩
    have eq : m * ((k : ℝ) + 1)=1 := div_mul_cancel₀ _ (by positivity : (k : ℝ) + 1≠0)
    have am : a m=(k : ℝ) * m := by
      dsimp [a]; rw [max_eq_right z.1.le, max_eq_left (by linarith [z.2])]; ring
    have bm : b m=(k : ℝ) * m := by
      dsimp [b]; rw [max_eq_left (by linarith [z.1]), max_eq_right (by linarith [z.2])]
      nlinarith only [eq]
    have p : (k : ℝ) * x≤a x := by
      have u := mul_le_mul_of_nonneg_left (le_max_right 0 x) (by positivity : (0 : ℝ)≤k)
      dsimp [a]; linarith only [u, le_max_left 0 (x - 1)]
    have q : 1 - x≤b x := by
      have u := mul_nonneg (by positivity : (0 : ℝ)≤k) (le_max_left 0 (-x))
      dsimp [b]; linarith only [u, le_max_right 0 (1 - x)]
    have sep : x≠m → (k : ℝ) * m<max (a x) (b x) := by
      intro ne; rcases lt_or_gt_of_ne ne with l|r
      · exact lt_of_lt_of_le (by nlinarith only [eq, l]) (q.trans (le_max_right ..))
      · exact (mul_lt_mul_of_pos_left r (by positivity : (0 : ℝ)<k)).trans_le
          (p.trans (le_max_left ..))
    have va : a 0 + b 0=1 := by norm_num [a, b]
    have step : x≠0 → 1<a x + b x := by
      intro ne; rcases lt_or_gt_of_ne ne with l|r
      · have nn : 0≤a x := by dsimp [a]; positivity
        linarith only [q, nn, l]
      · nlinarith only [p, q, r, mul_nonneg (sub_nonneg.mpr kk) r.le]
    constructor
    · by_cases e : x=m
      · simp [e]
      · rw [am, bm, max_self]; exact ⟨(sep e).le,⟨fun h => ((sep e).ne' h).elim, False.elim ∘ e⟩⟩
    · by_cases e : x=0
      · simp [e]
      · rw [va]; exact ⟨(step e).le,⟨fun h => ((step e).ne' h).elim, False.elim ∘ e⟩⟩

end MathlibExt.GameTheory.SharedStockTieCost
