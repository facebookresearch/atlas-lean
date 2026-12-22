/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rank prizes identified by effort incentives -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankPrizeInversion
open Finset

/-- **Gross gain from high effort in a two-tier contest.** There are $n$ participants, and
positions are indexed from zero for the highest prize. Given $i<n$ high-effort opponents,
choosing high effort gives a uniform position among the first $i+1$ ranks. Choosing low
effort instead gives a uniform position among the last $n-i$ ranks. The gain is the first
mean prize less the second; no effort cost is included. $T$ denotes the total purse.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares incentives for
a unilateral change. The uniformly tie-broken two-tier contest is defined here. -/
def gain (n : ℕ) (T : ℝ) (r : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range (i + 1), r j) / ((i : ℝ) + 1) - (T-∑ j ∈ range i, r j) / ((n : ℝ) - i)

/-- **Identify all prizes and test an incentive table.** Fix the total purse and the
reported gross effort gain for every possible count of high-effort rivals. Set $P_0=0$
and $P_{i+1}=(i+1)[g_i+(T-P_i)/(n-i)]$ for $i<n$. A nonnegative nonincreasing prize
schedule realizes the observations precisely when $P_n=T$ and the first $n$ increments
of $P$ are nonnegative and nonincreasing. Every such schedule has these same first $n$
prizes. In particular, consistency with the final purse is required even if all the
reconstructed prizes are ordered correctly. Budgets of zero and equal prizes are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, states a unilateral
payoff test. The inverse from effort gains to rank prizes is proved here. -/
theorem identify (n : ℕ) (T : ℝ) (g : ℕ → ℝ) :
    let P := fun i => Nat.rec 0 (fun j p => ((j : ℝ) + 1) * (g j + (T - p) / ((n : ℝ) - j))) i
    let r := fun i => P (i + 1) - P i
    let ordered := fun w : ℕ → ℝ => (∀ i < n, 0 ≤ w i) ∧ ∀ i, i + 1 < n → w (i + 1) ≤ w i
    let fits := fun w => ordered w ∧ (∑ i ∈ range n, w i)=T ∧ ∀ i < n, gain n T w i=g i
    ((∃ w, fits w) ↔ P n=T ∧ ordered r) ∧ (P n=T → ordered r → fits r) ∧
      ∀ w, fits w → ∀ i < n, w i=r i := by
  intro P r ordered fits
  have step i : P (i + 1)=((i : ℝ) + 1) * (g i + (T - P i) / ((n : ℝ) - i)) := rfl
  have pref w (ok : fits w) i (hi : i ≤ n) : (∑ j ∈ range i, w j)=P i := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have o := ok.2.2 i (by omega); dsimp [gain] at o
      have reali : 0 < (i : ℝ) + 1 := by positivity
      apply (div_left_inj₀ reali.ne').mp
      rw [step, mul_div_cancel_left₀ _ reali.ne',← ih (by omega)]
      linarith only [o]
  have uniq w (ok : fits w) i (hi : i < n) : w i=r i := by
    have h := pref w ok (i + 1) (by omega); rw [sum_range_succ, pref w ok i hi.le] at h
    dsimp [r]; linarith
  have telescope i : (∑ j ∈ range i, r j)=P i := by
    change (∑ j ∈ range i, (P (j + 1) - P j))=P i; rw [sum_range_sub]; change _ - 0=_; ring
  have construct (endP : P n=T) (ord : ordered r) : fits r := by
    refine ⟨ord, (telescope n).trans endP, ?_⟩; intro i _
    dsimp [gain]; rw [telescope, telescope, step, mul_div_cancel_left₀ _ (by positivity)]; ring
  refine ⟨⟨?_, fun h => ⟨r, construct h.1 h.2⟩⟩, construct, uniq⟩
  rintro ⟨w, ok⟩; refine ⟨(pref w ok n le_rfl).symm.trans ok.2.1, ?_, ?_⟩
  · intro i h; rw [← uniq w ok i h]; exact ok.1.1 i h
  · intro i h; rw [← uniq w ok _ h,← uniq w ok i (by omega)]; exact ok.1.2 i h

end MathlibExt.GameTheory.RankPrizeInversion
