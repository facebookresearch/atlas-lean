/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Funding equilibria with integer pledges and failure bonuses -/

@[expose] public section
namespace MathlibExt.GameTheory.RefundablePledgeBands
open Finset

/-- **Payoff from an integer pledge.** A project needs at least $T$ units in total. If
other contributors pledge $o$, a participant pledging $y$ gets project value $v$ less
the amount paid when the project is funded. Otherwise the pledge is returned with a
bonus $ry$. The refund itself is not counted as a gain. Each person's pledge has a cap.
The project is built on reaching the threshold, including exact equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, discusses a public project.
The capped discrete pledge and failure-bonus rule are defined here. -/
def payoff (T o y : ℕ) (v r : ℝ) := if T ≤ o + y then v - y else r * y

/-- **Complete pure equilibrium test for a refundable threshold project.** A funded
equilibrium collects exactly the target. Each positive contributor prefers paying its
pledge to reducing it by one and collecting the resulting failure bonus. A failed profile
is stable only if every contributor has reached its cap or the project is one unit short.
In the latter case every contributor with spare capacity must prefer its current bonus
to paying one extra unit to complete the project. These conditions are sufficient against
arbitrary unilateral changes, not just one-unit moves. Zero pledges and caps are allowed;
the target and the bonus rate are strictly positive. Ties do not force a deviation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, gives the public-project setting.
The full funded and failed equilibrium conditions for integer pledges are proved here. -/
theorem equilibria {I : Type*} [Fintype I] (x cap : I → ℕ) (v : I → ℝ) (T : ℕ)
    (r : ℝ) (positive : 0 < r) (target : 0 < T) (legal : ∀ i, x i ≤ cap i) :
    let S := ∑ i, x i
    let eq := ∀ i y, y ≤ cap i → payoff T (S - x i) y (v i) r ≤ payoff T (S - x i) (x i) (v i) r
    eq ↔ (S=T ∧ ∀ i, 0 < x i → r * ((x i : ℝ) - 1) ≤ v i - x i) ∨
      (S < T ∧ ∀ i, x i=cap i ∨ (S + 1=T ∧ v i - (x i + 1 : ℕ) ≤ r * x i)) := by
  classical
  intro S eq
  have le i : x i ≤ S := single_le_sum (fun j (_ : j ∈ univ) => Nat.zero_le (x j)) (mem_univ i)
  have total i : S - x i + x i=S := Nat.sub_add_cancel (le i)
  constructor
  · intro h; rcases lt_or_ge S T with small|big
    · right; refine ⟨small, ?_⟩; intro i; have xi := le i; rcases (legal i).eq_or_lt with e|spare
      · exact Or.inl e
      · right; have dev := h i (x i + 1) spare
        have one : T ≤ S + 1 := by
          by_contra! low; dsimp [payoff] at dev
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at dev
          push_cast at dev; linarith
        refine ⟨by omega, ?_⟩; simpa only [payoff, ite_eq_left (by omega : T ≤ S - x i + (x i + 1)),
          ite_eq_right (by omega : ¬T ≤ S - x i + x i)] using dev
    · left; have exactT : S=T := by
        by_contra ne; obtain ⟨j, above⟩ : ∃ j, 0 < x j := by
          by_contra! all0; have z : S=0 := sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (all0 i))
          omega
        have zx := le j; have jc := legal j
        have dev := h j (x j - 1) (by omega : x j - 1 ≤ cap j)
        dsimp [payoff] at dev; rw [ite_eq_left (by omega), ite_eq_left (by omega)] at dev
        rw [Nat.cast_sub (by omega)] at dev; norm_num at dev
      refine ⟨exactT, ?_⟩; intro i pos; have xi := le i; have ic := legal i
      have dev := h i (x i - 1) (by omega : x i - 1 ≤ cap i)
      dsimp [payoff] at dev
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.cast_sub (by omega)] at dev
      simpa only [Nat.cast_one] using dev
  · rintro (⟨atT, paid⟩|⟨small, full⟩) i y cy
    · have xi := le i; dsimp [payoff]; rw [ite_eq_left (by omega : T ≤ S - x i + x i)]
      split_ifs with fund
      · have z : x i ≤ y := by omega
        exact sub_le_sub_left (by exact_mod_cast z) _
      · have z : y + 1 ≤ x i := by omega
        have h : (y : ℝ) + 1 ≤ x i := by exact_mod_cast z
        exact (mul_le_mul_of_nonneg_left (by linarith) positive.le).trans (paid i (by omega))
    · have xi := le i; dsimp [payoff]; rw [ite_eq_right (by omega : ¬T ≤ S - x i + x i)]
      rcases full i with stuck|⟨one, no⟩
      · rw [ite_eq_right (by omega)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (cy.trans_eq stuck.symm)) positive.le
      · split_ifs with hit
        · have z : x i + 1 ≤ y := by omega
          exact (sub_le_sub_left (by exact_mod_cast z) _).trans no
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show y ≤ x i by omega)) positive.le

end MathlibExt.GameTheory.RefundablePledgeBands
