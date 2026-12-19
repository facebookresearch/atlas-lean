/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # A sharp additive efficiency bound on a bid grid -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TickAuctionWelfare

/-- **Utility under a tick-sized first-price rule.** With tick size $d>0$, each bidder reports
a nonnegative integer. A winner selected at the highest report pays that report times $d$;
the others pay nothing. Values are fixed nonnegative reals. Any deterministic tie rule is
allowed. Losing means utility zero, including when there are equal bids at the top.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.8, p. 167, gives the first-price rule.
This discrete report convention is defined here. -/
def utility {I : Type*} [DecidableEq I] (win : (I → ℕ) → I) (v : I → ℝ) (d : ℝ)
    (b : I → ℕ) (i : I) := if i=win b then v i - d * b i else 0

/-- **Welfare loss at an approximate pure equilibrium.** Suppose a deterministic winner rule
always chooses a highest integer report, the tick is $d>0$, and values are nonnegative. If
bidder $i$ cannot gain more than $e_i≥0$ by any unilateral bid, the winner $w$ satisfies
$v_i-v_w≤d+e_i+e_w$ for every loser. If the winner's bid in money units does not exceed its
value, the sharper bound $d+e_i$ suffices. No probability law or no-overbidding assumption
is needed for the first conclusion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.8, p. 167, asks for a multiplicative
welfare bound at equilibrium. The additive pure-profile estimates on a tick grid are proved here. -/
theorem loss {I : Type*} [DecidableEq I] (win : (I → ℕ) → I)
    (top : ∀ (b : I → ℕ) i, b i ≤ b (win b))
    (v e : I → ℝ) (d : ℝ) (hv : ∀ i, 0 ≤ v i) (b : I → ℕ)
    (best : ∀ i k, utility win v d (Function.update b i k) i ≤ utility win v d b i + e i) :
    let w := win b; let P := d * b w
    P ≤ v w + e w ∧ ∀ i ≠ w, v i ≤ P + d + e i ∧ v i - v w ≤ d + e i + e w ∧
      (P ≤ v w → v i - v w ≤ d + e i) := by
  intro w P
  have abst := best w 0
  have nonneg : 0 ≤ utility win v d (Function.update b w 0) w := by
    unfold utility; split_ifs <;> simp [hv]
  have price : P ≤ v w + e w := by
    change _ ≤ (if w=win b then v w - P else 0) + e w at abst
    rw [ite_eq_left (rfl : w=win b)] at abst; linarith
  refine ⟨price, ?_⟩; intro i ne
  let B := Function.update b i (b w + 1)
  have wins : i=win B := by
    by_contra h; have m := top B i; dsimp [B] at m
    rw [Function.update_self, Function.update_of_ne (Ne.symm h)] at m
    exact Nat.not_succ_le_self _ (m.trans (top b _))
  have dev := best i (b w + 1)
  change (if i=win B then v i - d * (B i) else 0) ≤
    (if i=w then v i - d * (b i) else 0) + e i at dev
  rw [ite_eq_left wins, ite_eq_right ne] at dev
  simp only [B, Function.update_self, Nat.cast_add, Nat.cast_one] at dev
  change d * (b w : ℝ) ≤ v w + e w at price; dsimp only [P]; refine ⟨by linarith, by linarith, ?_⟩
  intro h; linarith

/-- **A tied profile attains all three error terms.** Take two bidders, breaking ties in favor
of the first, both bidding one tick. For $0≤a≤d$ and $b≥0$, assign values $d-a$ and $2d+b$.
The first bidder's maximum unilateral gain is $a$ and the second's is $b$, realized by bidding
zero and two respectively. Welfare loss is exactly $d+a+b$, including when both errors vanish.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.8, p. 167, specifies arbitrary
deterministic tie breaking. The grid extremizer and exact gains are constructed here. -/
theorem tied_example (d a b : ℝ) (hd : 0 < d) (ha : a ∈ Set.Icc (0 : ℝ) d) (hb : 0 ≤ b) :
    let win := fun x : Bool → ℕ => decide (x false < x true)
    let v := fun i : Bool => if i then 2 * d + b else d - a
    let bids := fun _ : Bool => (1 : ℕ)
    let Δ := fun i k => utility win v d (Function.update bids i k) i - utility win v d bids i
    (∀ i k, Δ i k ≤ if i then b else a) ∧ Δ false 0=a ∧ Δ true 2=b ∧
      v true - v (win bids)=d + a + b ∧ (∀ i, 0 ≤ v i) := by
  intro win v bids Δ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k; cases i
    · by_cases z : k=0
      · subst k; simp [Δ, utility, win, bids, v]
      · have ge : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        simp [Δ, utility, win, bids, v, show ¬ k<1 by omega]
        nlinarith [mul_le_mul_of_nonneg_left ge hd.le, ha.1]
    · by_cases z : 1 < k
      · have ge : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        simp [Δ, utility, win, bids, v, z]; nlinarith [mul_le_mul_of_nonneg_left ge hd.le]
      · simp [Δ, utility, win, bids, v, z, hb]
  · simp [Δ, utility, win, bids, v]
  · norm_num [Δ, utility, win, bids, v]; ring
  · simp [v, win, bids]; ring
  · intro i; cases i <;> dsimp [v] <;> linarith [ha.2]

end MathlibExt.GameTheory.TickAuctionWelfare
