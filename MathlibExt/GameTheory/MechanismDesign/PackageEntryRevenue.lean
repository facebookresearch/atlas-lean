/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pivot revenue when a second unit bidder enters -/

@[expose] public section
namespace MathlibExt.GameTheory.PackageEntryRevenue

/-- **Total pivot revenue for two licenses.** The package bidder values the pair at $a$ and
one license at zero. Two other bidders want at most one license each, with values $b,c≥0$.
For $a≥0$, efficient welfare is $\max(a,b+c)$. Each pivot charge equals the best welfare
without that bidder minus the other bidders' welfare in the chosen allocation. Summing the
three charges subtracts twice the original welfare from the three deletion welfares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, gives a unit-value
example with two licenses. The arbitrary-value deletion formula is defined here. -/
def revenue (a b c : ℝ) := b + c + max a c + max a b - 2 * max a (b + c)

/-- **Entry and the revenue peak.** For nonnegative bids, while the package weakly wins, pivot
revenue equals the sum of both unit bids. When the two single-unit buyers weakly win instead,
their total payment is $(a-b)_++(a-c)_+$, where $x_+=\max(0,x)$. At an efficient tie the
two formulas agree. Holding $a,b$ fixed, the maximum entry revenue is $a$, attained at
$c=(a-b)_+$. Entry with zero value gives $\min(a,b)$ and every entrant bidding at least $a$
gives the same revenue $(a-b)_+$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, states the drop from one
billion to zero at its specified bids. The revenue branches, tie case and peak are proved here. -/
theorem entry_curve (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    revenue a b 0 = min a b ∧ revenue a b (max 0 (a - b)) = a ∧
    IsGreatest {z : ℝ | ∃ c ≥ 0, z = revenue a b c} a ∧ ∀ c ≥ 0,
      (b + c ≤ a → revenue a b c = b + c) ∧
      (a ≤ b + c → revenue a b c = max 0 (a - b) + max 0 (a - c)) ∧
      (a ≤ c → revenue a b c = max 0 (a - b)) := by
  have branches (c : ℝ) (hc : 0 ≤ c) :
      (b + c ≤ a → revenue a b c = b + c) ∧
      (a ≤ b + c → revenue a b c = max 0 (a - b) + max 0 (a - c)) ∧
      (a ≤ c → revenue a b c = max 0 (a - b)) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> unfold revenue <;>
      simp only [max_def] <;> split_ifs <;> linarith
  have peak : revenue a b (max 0 (a - b)) = a := by
    unfold revenue; simp only [max_def]; split_ifs <;> linarith
  refine ⟨?_, peak,⟨⟨_, le_max_left .., peak.symm⟩, ?_⟩, branches⟩
  · unfold revenue; simp only [max_def, min_def]; split_ifs <;> linarith
  · rintro _ ⟨c, hc, rfl⟩; unfold revenue; simp only [max_def]; split_ifs <;> linarith

/-- **When a strong entrant lowers receipts.** With a nonnegative package value $a$, incumbent
unit value $b≥0$ and entrant value $c≥a$, seller receipts are strictly less than without
entry exactly when $a>0$ and $2b>a$. Relative to the best possible entrant bid, the revenue
loss for such a strong entrant equals $\min(a,b)$. These statements include zero values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, gives one participation
reversal. The interval of incumbent bids yielding a strict reversal and the loss are proved here. -/
theorem strong_entrant (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) :
    (revenue a b c < revenue a b 0 ↔ 0 < a ∧ a < 2 * b) ∧ a - revenue a b c = min a b := by
  obtain ⟨baseline, _, _, curve⟩ := entry_curve a b ha hb
  rw [(curve c (ha.trans hc)).2.2 hc, baseline]; simp only [max_def, min_def]; split_ifs <;> grind

end MathlibExt.GameTheory.PackageEntryRevenue
