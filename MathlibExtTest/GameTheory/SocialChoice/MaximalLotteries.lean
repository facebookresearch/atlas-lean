/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MaximalLotteries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for maximal lotteries

Brandt's two examples (Trends in Computational Social Choice (2017), Section 1.2, Examples 2 and 3),
with five voters and candidates `a = 0`, `b = 1`, `c = 2`:

* Example 2: three voters rank `a ≻ b ≻ c` and two rank `b ≻ c ≻ a`. Candidate `a` is a Condorcet
  winner, so every maximal lottery puts probability one on it.
* Example 3: two voters rank `a ≻ b ≻ c`, two rank `b ≻ c ≻ a` and one ranks `c ≻ a ≻ b`. There is
  no Condorcet winner; the lottery `3/5 a + 1/5 b + 1/5 c` is maximal, and, the number of voters
  being odd, it is the only one.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.MaximalLotteries

open MathlibExt.Order MathlibExt.GameTheory.SocialChoice Convexity Finset
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

-- The strict total order ranking `a` above `b` when `r a < r b`.
abbrev ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total hne := lt_or_gt_of_ne fun e => hne (hr e)

-- The ranks of the candidates in the three rankings `a ≻ b ≻ c`, `b ≻ c ≻ a` and `c ≻ a ≻ b`.
def abc : Fin 3 → ℕ := ![0, 1, 2]
def bca : Fin 3 → ℕ := ![2, 0, 1]
def cab : Fin 3 → ℕ := ![1, 2, 0]

theorem abc_injective : Function.Injective abc := by decide
theorem bca_injective : Function.Injective bca := by decide
theorem cab_injective : Function.Injective cab := by decide

-- The margin of a profile of rank-given rankings, counted by computable filters.
theorem netPreference_ofRank (r : Fin 5 → Fin 3 → ℕ) (hr : ∀ i, Function.Injective (r i))
    (a b : Fin 3) :
    netPreference (fun i => ofRank (r i) (hr i)) a b =
      ((univ.filter fun i => r i a < r i b).card : ℤ) -
        ((univ.filter fun i => r i b < r i a).card : ℤ) := by
  unfold netPreference
  congr 3 <;> ext i <;> simp

/-! ### Example 2 -/

def r₂ : Fin 5 → Fin 3 → ℕ := ![abc, abc, abc, bca, bca]

theorem r₂_injective : ∀ i, Function.Injective (r₂ i) := by decide

-- Example 2's profile.
abbrev P₂ : Profile (Fin 3) (Fin 5) := fun i => ofRank (r₂ i) (r₂_injective i)

-- Candidate `a` is a Condorcet winner.
theorem isCondorcetWinner_P₂ : IsCondorcetWinner P₂ 0 := by
  intro b hb
  rw [majorityPrefers_iff_netPreference_pos, netPreference_ofRank]
  fin_cases b
  · exact absurd rfl hb
  · decide
  · decide

-- Every maximal lottery puts probability one on `a`.
example (p : StdSimplex ℝ (Fin 3)) (hp : IsMaximalLottery P₂ p) : p.weights 0 = 1 :=
  (exists_isMaximalLottery_and_eq_of_odd P₂).2.1 0 isCondorcetWinner_P₂ p hp

/-! ### Example 3 -/

def r₃ : Fin 5 → Fin 3 → ℕ := ![abc, abc, bca, bca, cab]

theorem r₃_injective : ∀ i, Function.Injective (r₃ i) := by decide

-- Example 3's profile.
abbrev P₃ : Profile (Fin 3) (Fin 5) := fun i => ofRank (r₃ i) (r₃_injective i)

-- Its margins: `a` beats `b` by one, `c` beats `a` by one and `b` beats `c` by three.
theorem netPreference_P₃ (a b : Fin 3) :
    netPreference P₃ a b = ![![0, 1, -1], ![-1, 0, 3], ![1, -3, 0]] a b := by
  rw [netPreference_ofRank]
  fin_cases a <;> fin_cases b <;> decide

-- The lottery `3/5 a + 1/5 b + 1/5 c`.
noncomputable def ℓ₃ : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 5, 1 / 5, 1 / 5]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Fin.sum_univ_three]
    norm_num

-- It is a maximal lottery: its expected margin over every candidate is zero.
theorem isMaximalLottery_ℓ₃ : IsMaximalLottery P₃ ℓ₃ := by
  intro b
  simp only [Fin.sum_univ_three, netPreference_P₃, ℓ₃, Finsupp.coe_equivFunOnFinite_symm]
  fin_cases b <;> norm_num

-- With five voters, it is the only maximal lottery.
example (p : StdSimplex ℝ (Fin 3)) (hp : IsMaximalLottery P₃ p) : p = ℓ₃ :=
  (exists_isMaximalLottery_and_eq_of_odd P₃).2.2 (by decide) p ℓ₃ hp isMaximalLottery_ℓ₃

end MathlibExtTest.GameTheory.SocialChoice.MaximalLotteries
