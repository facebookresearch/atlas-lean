/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Robust surcharges when the two recorded price ladders are unpaired -/

@[expose] public section
namespace MathlibExt.GameTheory.AnonymousFallbackMarkup
open Finset

/-- **Extra receipts from offering a priority buyer a posted upgrade.** In market $i$
there is a committed fallback sale at $i$. Offer the item first at $i+h$ to a priority
buyer with acceptance limit $n+p(i)$; at equality the buyer accepts. On refusal the
fallback sale takes place. Thus the surcharge is earned only in the accepting markets.
Both price ladders are public but their pairing $p$ on indices below $n$ is not.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, involves a price
threshold. The priority sale and unpaired fallback prices are defined here. -/
def extra (n h : ℕ) (p : ℕ → ℕ) := h * ((range n).filter fun i => i + h≤n + p i).card

/-- **A cyclic pairing prices the sharp guarantee and forces the middle markup.**
On a ladder of $n=2k+1$ markets the least extra receipts at each nonnegative integer
surcharge $h$ equal $h(n+1-h)$, where subtraction truncates at zero. The lower bound
is attained by an actual permutation on the entire recorded ladder; no independence
or probabilistic pairing is assumed. Consequently the only best guaranteed surcharge
is $k+1$, with receipts $(k+1)^2$. In contrast, if equal ranks are paired, the seller
could charge $n$ and collect from all $n$ priority buyers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, describes threshold
sales. The worst pairing and optimal integer surcharge are proved here. -/
theorem ladder (k : ℕ) :
    let n := 2 * k + 1
    let legal := fun (p : ℕ → ℕ) => (∀ i : ℕ, i < n → p i < n) ∧
      (∀ i : ℕ, i < n → ∀ j : ℕ, j < n → p i = p j → i = j)
    let W := fun h => h * (n + 1 - h)
    (∀ h, IsLeast {z | ∃ p, legal p ∧ z=extra n h p} (W h)) ∧ extra n n id=n * n ∧
      (∀ h, W h≤(k + 1) ^ 2 ∧ (W h=(k + 1) ^ 2 ↔ h=k + 1)) := by
  intro n legal W
  have worst h : IsLeast {z | ∃ p, legal p ∧ z=extra n h p} (W h) := by
    by_cases zero : h=0
    · subst h; refine ⟨⟨id,⟨fun _ l => l, fun _ _ _ _ eq => eq⟩, by simp [W, extra]⟩, ?_⟩
      rintro z ⟨p, _, rfl⟩; simp [W, extra]
    · let r := n + 1 - h; have rn : r≤n := by dsimp [r]; omega
      have forced i (lt : i<r) : i + h≤n := by dsimp [r] at lt; omega
      let p := fun i => if i<r then i + (n - r) else i - r
      have ok : legal p := by
        constructor
        · intro i lim; dsimp [p]; split_ifs <;> omega
        · intro i li j lj eq; dsimp [p] at eq; split_ifs at eq <;> omega
      have count : ((range n).filter fun i => i + h≤n + p i)=range r := by
        ext i; simp only [mem_filter, mem_range]; constructor
        · rintro ⟨li, yes⟩; by_contra! no; dsimp [p] at yes
          rw [ite_eq_right (not_lt.mpr no)] at yes
          dsimp [r] at *; omega
        · intro l; exact ⟨lt_of_lt_of_le l rn, (forced _ l).trans (Nat.le_add_right ..)⟩
      refine ⟨⟨p, ok, by dsimp [W, extra]; rw [count, card_range]⟩, ?_⟩
      rintro z ⟨q, _, rfl⟩; dsimp [W, extra]; apply Nat.mul_le_mul_left
      calc r=(range r).card := (card_range _).symm
        _ ≤ _ := card_le_card fun i hi => mem_filter.mpr
          ⟨mem_range.mpr ((mem_range.mp hi).trans_le rn),
          (forced _ (mem_range.mp hi)).trans (Nat.le_add_right ..)⟩
  refine ⟨worst, ?_, ?_⟩
  · simp [extra, Nat.add_comm]
  · intro h; by_cases le : h≤n + 1
    · have diff : ((k:ℤ) + 1) ^ 2 - (W h:ℤ)=((h:ℤ) - (k + 1)) ^ 2 := by
        dsimp [W]; rw [Nat.cast_sub le]; dsimp [n]; ring
      constructor
      · exact_mod_cast (show (W h:ℤ)≤((k:ℤ) + 1) ^ 2 by
          linarith only [diff, sq_nonneg ((h:ℤ) - (k + 1))])
      · constructor
        · intro eq; rw [eq] at diff; push_cast at diff
          by_contra ne; have z : (h:ℤ)≠k + 1 := by exact_mod_cast ne
          nlinarith only [diff, sq_pos_of_ne_zero (sub_ne_zero.mpr z)]
        · rintro rfl; dsimp [W, n]; rw [show 2 * k + 1 + 1 - (k + 1)=k + 1 by omega]; ring
    · have z : W h=0 := by dsimp [W]; rw [Nat.sub_eq_zero_of_le (by omega)]; simp
      rw [z]; exact ⟨Nat.zero_le _, iff_of_false (by positivity) (by dsimp [n] at le; omega)⟩

end MathlibExt.GameTheory.AnonymousFallbackMarkup
