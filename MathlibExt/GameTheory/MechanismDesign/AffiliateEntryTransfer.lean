/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Internal entry charges in markets with common ownership -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AffiliateEntryTransfer

/-- **Gross receipts of a group of brands sharing a market.** If $x$ of the $N$ brands
belong to one owner and the market offers prize $v$, these brands together collect
$v x/N$. A market with no brands gives zero receipts. Market prizes do not depend on
the brands' owners, and no capacity constraint or fixed entry payment is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.3.1, p. 158, considers equal
sharing between active teams. Receipts of commonly owned brands are defined here. -/
def gross (v : ℝ) (N x : ℕ) := v * x / N

/-- **A brand's internal charge is the harm to its sister brands.** For nonnegative
prizes and $1≤x≤N$, subtracting $v(x-1)/(N(N-1))$ from its gross share is the unique
charge making one brand's return equal the group's withdrawal margin. The charge is zero
at a monopoly with one brand. The difference between the charged returns of two markets
then exactly prices a one-brand move for the entire owner, even when one market opens
or closes. At fixed occupancy $N≥2$, combining two owners with $x,y$ incumbent brands
raises total internal charges by $2vxy/(N(N-1))$: the prize times the probability that
two distinct brands sampled in order come from opposite merging groups. The premium is
positive precisely when both groups are present and the prize is positive. Charges
are transfers within the owner, not additional revenue from customers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.3.1, p. 158, gives the market
sharing incentives. The internal fee and fixed-occupancy merger comparison are derived here. -/
theorem charges :
    let fee := fun (v : ℝ) (N x : ℕ) => v * (x - 1 : ℕ) / ((N : ℝ) * (N - 1 : ℕ))
    let net := fun v N x => gross v N 1 - fee v N x
    let collect := fun (v : ℝ) (N x : ℕ) => (x : ℝ) * fee v N x
    (∀ v : ℝ,∀ N x : ℕ, 1 ≤ x → x ≤ N → ∀ f : ℝ,
      gross v N 1 - f=gross v N x - gross v (N - 1) (x - 1) ↔ f=fee v N x) ∧
      (∀ v w : ℝ,∀ N x M y : ℕ, 1 ≤ x → x ≤ N → y ≤ M →
        net w (M + 1) (y + 1) - net v N x=
          (gross v (N - 1) (x - 1) + gross w (M + 1) (y + 1)) - (gross v N x + gross w M y)) ∧
      ∀ v : ℝ, 0 ≤ v → ∀ N x y : ℕ, x + y ≤ N →
        0 ≤ collect v N x ∧ collect v N x ≤ gross v N x ∧
        (2 ≤ N → collect v N (x + y) - collect v N x - collect v N y=
          v * (2 * x * y) / ((N : ℝ) * (N - 1 : ℕ)) ∧
          (collect v N x + collect v N y < collect v N (x + y) ↔ 0 < v ∧ 0 < x ∧ 0 < y)) := by
  intro fee net collect
  have zero v x : fee v 1 x=0 := by simp [fee]
  have den (N : ℕ) (many : 2 ≤ N) : 0 < (N : ℝ) * (N - 1 : ℕ) := by
    have a : 0 < N := by omega
    have b : 0 < N - 1 := by omega
    exact mul_pos (by exact_mod_cast a) (by exact_mod_cast b)
  have margin (v : ℝ) (N x : ℕ) (inc : 1 ≤ x) (cap : x ≤ N) :
      net v N x=gross v N x - gross v (N - 1) (x - 1) := by
    by_cases first : N=1
    · have one : x=1 := by omega
      simp [first, one, net, fee, gross]
    · have n2 : 2 ≤ N := by omega
      have n0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have n1 : (N : ℝ) - 1 ≠ 0 := by
        have t : (2 : ℝ) ≤ N := by exact_mod_cast n2
        linarith
      dsimp [net, fee, gross]; push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub inc]
      field_simp [n0, n1]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro v N x inc cap f; rw [← margin v N x inc cap]; dsimp [net]
    constructor <;> intro h <;> linarith
  · intro v w N x M y inc cap yc
    rw [margin v N x inc cap, margin w (M + 1) (y + 1) (by omega) (by omega)]
    simp; ring
  · intro v nv N x y fits
    have coll (j : ℕ) : collect v N j=v * ((j : ℝ) * (j - 1)) / ((N : ℝ) * (N - 1 : ℕ)) := by
      cases j with
      | zero => simp [collect, fee]
      | succ j => dsimp [collect, fee]; push_cast; ring
    have non j : 0 ≤ collect v N j := by dsimp [collect, fee]; positivity
    refine ⟨non _, ?_, ?_⟩
    · by_cases n2 : 2 ≤ N
      · have cap : x - 1 ≤ N - 1 := by omega
        have dpos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1)
        have rat := (div_le_one dpos).2 (by exact_mod_cast cap : ((x - 1 : ℕ) : ℝ) ≤ (N - 1 : ℕ))
        have non : 0 ≤ gross v N x := by dsimp [gross]; positivity
        calc
          _ = gross v N x * (((x - 1 : ℕ) : ℝ) / (N - 1 : ℕ)) := by
            dsimp [collect, fee, gross]; ring
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left rat non
      · have h : N=0 ∨ N=1 := by omega
        rcases h with h | h
        · simp [h, collect, fee, gross]
        · rw [h]; change (x : ℝ) * fee v 1 x ≤ gross v 1 x; rw [zero, mul_zero]
          dsimp [gross]; positivity
    · intro n2; have d := den N n2; have diff : collect v N (x + y) - collect v N x - collect v N y=
          v * (2 * x * y) / ((N : ℝ) * (N - 1 : ℕ)) := by simp only [coll, Nat.cast_add]; ring
      refine ⟨diff, ?_⟩
      rw [show collect v N x + collect v N y < collect v N (x + y) ↔
        0 < collect v N (x + y) - collect v N x - collect v N y by
          constructor <;> intro h <;> linarith, diff,
        div_pos_iff_of_pos_right d]; constructor
      · intro h; constructor
        · by_contra! z; have : v=0 := le_antisymm z nv; simp [this] at h
        · constructor <;> by_contra! z <;> simp [Nat.eq_zero_of_le_zero z] at h
      · rintro ⟨v, x, y⟩; positivity

end MathlibExt.GameTheory.AffiliateEntryTransfer
