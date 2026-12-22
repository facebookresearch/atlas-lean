/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Separated gains along a capped hybrid profile

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan telescopes successive acceptance differences in a hybrid
sequence. The sharp spacing-sensitive converse with heterogeneous caps is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SeparatedHybridGainThreshold
open Finset

/-- **Extremal no-witness increments for a window starting at $j$.** Inside a
width-$h$ window use each site's full cap. Outside it spend at most the threshold
$e$ per gain. These are increments, not levels: acceptance levels are their partial
sums, and their total is the endpoint advantage from the first to the last hybrid.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan uses consecutive differences of hybrid acceptance
probabilities. The window-saturated gain profile is defined here. -/
def profile (c : ℕ → ℝ) (e : ℝ) (h j i : ℕ) :=
  if j ≤ i ∧ i < j+h then c i else min (c i) e

/-- **The exact endpoint threshold forcing two separated strict hybrid gains.**
Take a nonempty path, positive width $h$, nonnegative threshold and heterogeneous
nonnegative gain caps. For a prescribed nonnegative total, a monotone profile avoiding
two threshold exceedances at distance at least $h$ exists precisely up to the largest
window profile sum, inclusive. An attaining window can be clipped by the right end.
The result does not require the total to exceed one; for a probability path one
additionally takes total at most one and starts at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan telescopes acceptance differences along a hybrid sequence.
The exact spaced-witness threshold and attainment for every permitted total are proved here. -/
theorem threshold (n h : ℕ) (c : ℕ → ℝ) (e T : ℝ) (sites : 0 < n) (width : 0 < h)
    (nn : ∀ i < n, 0 ≤ c i) (pe : 0 ≤ e) (total : 0 ≤ T) :
    let U := range n; let bill := fun j ↦ ∑ i∈U,profile c e h j i
    let limit := U.sup' (nonempty_range_iff.mpr sites.ne') bill
    (∃ x : ℕ → ℝ,(∀ i<n,0≤x i ∧ x i≤c i) ∧ (∑ i∈U,x i)=T ∧
      ∀ i<n,∀ k<n,i < k → i+h≤k → x i≤e ∨ x k≤e) ↔ T≤limit := by
  classical
  intro U bill limit
  have bounds j i (hi : i∈U) : 0≤profile c e h j i ∧ profile c e h j i≤c i := by
    dsimp [profile]; split
    · exact ⟨nn i (mem_range.mp hi),le_rfl⟩
    · exact ⟨le_min (nn i (mem_range.mp hi)) pe,min_le_left _ _⟩
  constructor
  · rintro ⟨x,cap,price,no⟩; let B := U.filter (fun i ↦ e<x i)
    suffices cover : ∃ j∈U,∀ i∈U,x i≤profile c e h j i by
      obtain ⟨j,hj,bound⟩ := cover; rw [←price]; exact (sum_le_sum bound).trans (le_sup' bill hj)
    by_cases b : B.Nonempty
    · let j := B.min' b; have inside := mem_filter.mp (min'_mem B b); change j∈U ∧ e<x j at inside
      refine ⟨j,inside.1,?_⟩; intro i hi; dsimp [profile]; split
      · exact (cap i (mem_range.mp hi)).2
      · rename_i out; apply le_min (cap i (mem_range.mp hi)).2; by_contra! big
        have him : i∈B := mem_filter.mpr ⟨hi,big⟩; have lower := min'_le B i him
        have apart : j+h ≤ i := by change j ≤ i at lower; omega
        exact (no j (mem_range.mp inside.1) i (mem_range.mp hi) (by omega) apart).elim
          (not_le.mpr inside.2) (not_le.mpr big)
    · refine ⟨0,mem_range.mpr sites,?_⟩; intro i hi; dsimp [profile]; split
      · exact (cap i (mem_range.mp hi)).2
      · apply le_min (cap i (mem_range.mp hi)).2; by_contra! big
        exact b ⟨i,mem_filter.mpr ⟨hi,big⟩⟩
  · intro allow; obtain ⟨j,hj,maximal⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr sites.ne') bill
    change limit=bill j at maximal
    by_cases z : limit=0
    · have t0 : T=0 := by linarith
      refine ⟨fun _ ↦ 0,fun i hi ↦ ⟨le_rfl,nn _ hi⟩,by simp [t0],?_⟩
      exact fun _ _ _ _ _ _ ↦ Or.inl pe
    · have pl : 0<limit := lt_of_le_of_ne (total.trans allow) (Ne.symm z)
      let t := T/limit; have pt : 0≤t := div_nonneg total pl.le
      have lt : t≤1 := (div_le_one₀ pl).mpr allow
      refine ⟨fun i ↦ t*profile c e h j i,fun i hi ↦
        ⟨mul_nonneg pt (bounds j i (mem_range.mpr hi)).1,
        (mul_le_of_le_one_left (bounds j i (mem_range.mpr hi)).1 lt).trans
          (bounds j i (mem_range.mpr hi)).2⟩,?_,?_⟩
      · rw [←mul_sum]; change t*bill j=T; rw [←maximal]; exact div_mul_cancel₀ _ z
      · intro i hi k hk _ apart
        have out m (hm : m<n) (no : ¬(j ≤ m ∧ m < j+h)) : t*profile c e h j m≤e := by
          exact (mul_le_of_le_one_left (bounds j m (mem_range.mpr hm)).1 lt).trans
            (by simp [profile,no])
        by_cases first : j ≤ i ∧ i < j+h
        · exact .inr (out k hk (by omega))
        · exact .inl (out i hi first)

end MathlibExt.Probability.SeparatedHybridGainThreshold
