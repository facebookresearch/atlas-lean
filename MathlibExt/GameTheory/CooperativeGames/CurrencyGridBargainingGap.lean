/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rounding and proposer disadvantage in a stationary alternating-offer bargain -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CurrencyGridBargainingGap

/-- **A stationary offer against the promised return offer.** An integer pot $K$
is divided in whole coins, offers alternate after refusal, and both parties discount
one round by $d$. When the current proposer offers $m$ to the responder, the return
offer would give $n$ back to today's proposer. The responder accepts at indifference.
A supported offer leaves the responder at least its discounted continuation; every
strictly cheaper legal offer would be rejected. The proposer must also weakly
prefer immediate division to deliberately inducing a delay.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares
unilateral alternatives. The coin grid and tie convention are specified here. -/
def supported (K : ℕ) (d : ℝ) (m n : ℕ) :=
  m≤K ∧ n≤K ∧ d * ((K : ℝ) - n)≤m ∧ (∀ j<m, (j : ℝ)<d * (K - n)) ∧ d * n≤(K : ℝ) - m

/-- **Integer offers can make either identical bargainer a disadvantaged proposer.**
For any integer pot and $0<d<1$, two stationary offers support each other exactly
when each leaves a rounding slack in $[0,1)$ over the responder's continuation,
with both offers in the pot. Their difference in coin amounts must be strictly
less than $1/(1-d)$ in magnitude. Conversely, for every integer $k≥2$, a pot of
$3k+1$ and discount $k/(k+1)$ support offers of $2k$ and $k$ in either assignment.
The same game can thus have the opening proposer retain only $k+1$ while the
responder gets $2k$, or retain $2k+1$ with the roles reversed. The possible gap
grows without bound despite equal discount rates and immediate agreement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the
one-player comparison. The rounded stationary pairs and role reversal are proved here. -/
theorem stationary :
    let both := fun K d m n => supported K d m n ∧ supported K d n m
    (∀ K m n : ℕ,∀ d ∈ Set.Ioo (0 : ℝ) 1, both K d m n ↔ m≤K ∧ n≤K ∧
      (m : ℝ) - d * (K - n) ∈ Set.Ico 0 1 ∧ (n : ℝ) - d * (K - m) ∈ Set.Ico 0 1) ∧
      (∀ K m n : ℕ,∀ d ∈ Set.Ioo (0 : ℝ) 1, both K d m n → |(m : ℝ) - n|<1 / (1 - d)) ∧
        ∀ k : ℕ, 2≤k → let d := (k : ℝ) / (k + 1); let K := 3 * k + 1
        both K d (2 * k) k ∧ both K d k (2 * k) ∧ K - 2 * k<2 * k ∧ k<K - k := by
  intro both
  have side (K m n : ℕ) (d : ℝ) (discount : d ∈ Set.Ioo 0 1) (mk : m≤K) (nk : n≤K) :
      supported K d m n ↔ (m : ℝ) - d * (K - n) ∈ Set.Ico 0 1 := by
    have mc : (m : ℝ)≤K := by exact_mod_cast mk
    have nc : (n : ℝ)≤K := by exact_mod_cast nk
    have pv := mul_nonneg discount.1.le (sub_nonneg.mpr nc)
    constructor
    · rintro ⟨_, _, lo, cheap, _⟩; refine ⟨by linarith, ?_⟩
      cases m with
      | zero => push_cast; linarith
      | succ m => have h := cheap m (by omega); push_cast; linarith only [h]
    · rintro ⟨lo, hi⟩; refine ⟨mk, nk, by linarith, ?_, ?_⟩
      · intro j lt; have h : (j : ℝ) + 1≤m := by exact_mod_cast (Nat.succ_le_of_lt lt)
        linarith
      · have lim := mul_le_of_le_one_left (sub_nonneg.mpr nc) discount.2.le
        have legal : m + n≤K := by
          by_contra! no; have cmp : (K : ℝ) + 1≤m + n := by exact_mod_cast (Nat.succ_le_of_lt no)
          linarith only [cmp, hi, lim]
        have h : (m : ℝ) + n≤K := by exact_mod_cast legal
        linarith only [h, mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) discount.2.le]
  have check (K m n : ℕ) d (hd : d ∈ Set.Ioo (0 : ℝ) 1) : both K d m n ↔ m≤K ∧ n≤K ∧
      (m : ℝ) - d * (K - n) ∈ Set.Ico 0 1 ∧ (n : ℝ) - d * (K - m) ∈ Set.Ico 0 1 := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨a.1, a.2.1, (side _ _ _ _ hd a.1 a.2.1).1 a,
        (side _ _ _ _ hd a.2.1 a.1).1 b⟩
    · rintro ⟨mk, nk, a, b⟩; exact ⟨(side _ _ _ _ hd mk nk).2 a, (side _ _ _ _ hd nk mk).2 b⟩
  refine ⟨check, ?_, ?_⟩
  · intro K m n d hd ok; obtain ⟨_, _, a, b⟩ := (check _ _ _ _ hd).1 ok
    rw [abs_lt]; constructor
    · rw [← neg_div, div_lt_iff₀ (sub_pos.mpr hd.2)]; nlinarith only [a.1, b.2]
    · apply (lt_div_iff₀ (sub_pos.mpr hd.2)).2; nlinarith only [b.1, a.2]
  · intro k many d K; have kp : 0<(k : ℝ) := by exact_mod_cast (show 0<k by omega)
    have den : 0<(k : ℝ) + 1 := by positivity
    have hd : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos kp den, (div_lt_iff₀ den).2 (by linarith)⟩
    have eq : d * ((k : ℝ) + 1)=k := div_mul_cancel₀ _ den.ne'
    have pair : both K d (2 * k) k := by
      apply (check _ _ _ _ hd).2; dsimp [K]; push_cast
      refine ⟨by omega, by omega,⟨?_, ?_⟩,⟨?_, ?_⟩⟩ <;> nlinarith only [eq, hd.1, hd.2]
    exact ⟨pair,⟨pair.2, pair.1⟩, by dsimp [K]; omega, by dsimp [K]; omega⟩

end MathlibExt.GameTheory.CurrencyGridBargainingGap
