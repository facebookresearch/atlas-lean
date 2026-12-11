/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Leave-one-out pricing on two bid levels -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoTierExclusionPricing

/-- **Optimal posted price on two bid levels.** Suppose $h$ bidders offer $H$, the remaining
bidders offer $L$, and there are $n$ bidders in total. For $0<L<H$, the two candidate revenues
are $hH$ and $nL$. Choose the high price at equality. In particular the comparison works when
all remaining bids are high, provided at least one bidder remains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, compares two candidate
prices on its bid vector. This tie convention and general two-level comparison are defined here. -/
def price (H L : ℝ) (h n : ℕ) := if (n : ℝ) * L ≤ (h : ℝ) * H then H else L

/-- **Actual receipts with an excluded own bid.** In a group with $h+2$ high bids and $l+1$
low bids, offer each bidder the optimal posted price computed from all the others. A bidder
accepts a price equal to its bid. Supply is unlimited, all high bidders can buy, and a low
bidder pays only if offered the low price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, computes receipts for a
particular group of high and low bidders. The finite-count revenue convention is defined here. -/
def receipts (h l : ℕ) (H L : ℝ) :=
  let nh := h + 2; let nl := l + 1; let N := nh + nl - 1
  let ph := price H L (nh - 1) N; let pl := price H L nh N
  (nh : ℝ) * ph + (nl : ℝ) * (if pl ≤ L then pl else 0)

/-- **Three revenue regimes with the boundary ties included.** Write $u=h+2$ for the high
population and $v=l+1$ for the low population. Both leave-one-out profiles have $u+v-1$
bidders. If $(u+v-1)L≤(u-1)H$, every offer is high and revenue is $uH$. If instead
$uH<(u+v-1)L$, every offer is low and revenue is $(u+v)L$. Between these two regions only
high bidders buy, all at $L$, giving $uL$. Here $0<L<H$; ties select the high price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, gives one interior bad
profile and states arbitrarily poor revenue is possible. The full partition is proved here. -/
theorem regimes (h l : ℕ) (H L : ℝ) (hL : 0 < L) (hH : L < H) :
    let u : ℝ := (h : ℝ) + 2; let v : ℝ := (l : ℝ) + 1; let k := (u + v - 1) * L
    receipts h l H L = if k ≤ (u - 1) * H then u * H else
      if u * H < k then (u + v) * L else u * L := by
  intro u v k
  have n : h + 2 + (l + 1) - 1 = h + l + 2 := by omega
  simp only [receipts, price, n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  dsimp [u, v, k]; split_ifs <;> push_cast at * <;> nlinarith

/-- **Unbounded benchmark ratio with only two high bidders.** For $m≥2$ take two bids equal
to $m$ and $m$ bids equal to one. The best posted price selling at least two units earns
$2m$ whereas leave-one-out pricing earns two. Thus the benchmark divided by receipts is
exactly $m$, with no growth in the number of high bids needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, states unbounded weakness
relative to the two-sale benchmark. The two-high-bid family and exact ratio are proved here. -/
theorem two_high (m : ℕ) (hm : 2 ≤ m) :
    let r := receipts 0 (m - 1) m 1
    let benchmark := max (2 * (m : ℝ)) ((m : ℝ) + 2)
    r=2 ∧ benchmark=2 * m ∧ benchmark / r=m := by
  intro r benchmark
  have h := regimes 0 (m - 1) (m : ℝ) 1 (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  have cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  change r = _ at h; rw [cast] at h
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have eq : r=2 := by norm_num at h; split_ifs at h <;> nlinarith
  have be : benchmark=2 * m := max_eq_left (by linarith)
  exact ⟨eq, be, by rw [be, eq]; ring⟩

end MathlibExt.GameTheory.TwoTierExclusionPricing
