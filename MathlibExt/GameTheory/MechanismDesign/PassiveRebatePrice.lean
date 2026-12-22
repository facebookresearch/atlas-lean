/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Passive registration and population-shared auction rebates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PassiveRebatePrice

/-- **Rebate pool net of participation fees.** In a second-price sale with at least three
incumbents, give each registered participant one population share of the receipt from
rerunning the sale without it. For the coalition in question let $S$ sum its incumbent
leave-one-out receipts. Suppose $m$ passive registrations leave all incumbent numerators
unchanged, and each has the original sale receipt $V$ as its numerator. Their aggregate
net rebate is $(S+mV)/(n+m)-mc$, where $n$ is the original population and $c$ the fee per
additional registration. Allocation and item payoff are held fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, describes the second
price; Remark 15.3.3, p. 270, permits offsets independent of one's report. The rebate pool
with a participation fee is defined here. -/
def net (n : ℕ) (S V c : ℝ) (m : ℕ) := (S + m * V) / (n + m : ℝ) - m * c

/-- **Fee threshold and all optimal registration counts.** Write $D=nV-S≥0$. The marginal
gross rebate for the next passive registration after $m$ is $D/[(n+m)(n+m+1)]$. No count
of extra registrations strictly improves the original net rebate exactly when the fee is
at least $D/[n(n+1)]$. Under an integer cap $K$, all maximizing counts are characterized
by the previous marginal being at least the fee when $m>0$, and the next marginal being
at most the fee when $m<K$. Weak inequalities retain exact ties, including a flat objective
when both the fee and the dilution numerator are zero. These are coalition-level changes,
not a claim that the auctioneer's retained revenue vanishes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, and Remark 15.3.3,
p. 270, give the price rule and report-independent offsets. The participation fee criterion
and the finite-cap optimization are proved here. -/
theorem threshold (n : ℕ) (S V c : ℝ) (pn : 0 < n) (budget : S ≤ n * V) :
    let marginal := fun m : ℕ => (n * V - S) / (((n : ℝ) + m) * (n + m + 1))
    (∀ m, net n S V c (m + 1) - net n S V c m=marginal m - c) ∧
      ((∀ m, net n S V c m ≤ net n S V c 0) ↔ marginal 0 ≤ c) ∧
      ∀ K m, m ≤ K → ((∀ j ≤ K, net n S V c j ≤ net n S V c m) ↔
        (0 < m → c ≤ marginal (m - 1)) ∧ (m < K → marginal m ≤ c)) := by
  intro marginal; have nr : (0 : ℝ) < n := by exact_mod_cast pn
  have diff (m : ℕ) : net n S V c (m + 1) - net n S V c m=marginal m - c := by
    dsimp [net, marginal]; push_cast
    have h : (0 : ℝ) < n + m := by positivity
    have k : (0 : ℝ) < n + (m + 1) := by positivity
    field_simp; ring
  have down : Antitone marginal := by
    intro i j ij; have h : (i : ℝ) ≤ j := by exact_mod_cast ij
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr budget) (by positivity)
    apply mul_le_mul <;> linarith
  have classify K m (mk : m ≤ K) : (∀ j ≤ K, net n S V c j ≤ net n S V c m) ↔
      (0 < m → c ≤ marginal (m - 1)) ∧ (m < K → marginal m ≤ c) := by
    constructor
    · intro best; constructor
      · intro pm; have h := best (m - 1) (by omega); have d := diff (m - 1)
        rw [show m - 1 + 1=m by omega] at d; linarith
      · intro lt; have h := best (m + 1) (by omega); linarith [diff m]
    · rintro ⟨left, right⟩ j jk; rcases le_total j m with le|le
      · have go (k : ℕ) (km : j + k ≤ m) : net n S V c j ≤ net n S V c (j + k) := by
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            apply (ih (by omega)).trans
            have h := (left (by omega)).trans (down (by omega : j + k ≤ m - 1))
            change net n S V c (j + k) ≤ net n S V c ((j + k) + 1)
            linarith [diff (j + k)]
        simpa [Nat.add_sub_of_le le] using go (m - j) (by omega)
      · induction j, le using Nat.le_induction with
        | base => exact le_rfl
        | succ j le ih =>
          apply le_trans _ (ih (by omega)); have h := (down le).trans (right (by omega))
          linarith [diff j]
  refine ⟨diff,⟨?_, ?_⟩, classify⟩
  · intro all; linarith [all 1, diff 0]
  · intro stop m; apply (classify m 0 (Nat.zero_le _)).2 ⟨by omega, fun _ => stop⟩ m le_rfl

end MathlibExt.GameTheory.PassiveRebatePrice
