/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Worst lost gains from trade with a per-trade subsidy limit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SubsidizedTradeRegret

/-- **Realized loss against efficient bilateral trade.** The seller's cost $c$ and
buyer's value $v$ are in $[0,1]$. The seller is offered $s$, the buyer is charged $b$,
and trade requires both to accept; each accepts at equality. Transfers are not resource
costs. Thus a missed efficient trade loses $v-c$ and a completed inefficient trade
loses $c-v$. On all other profiles there is no regret.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, p. 284, asks about bilateral
trade. The posted quotes and realized resource loss are defined here. -/
def regret (s b c v : ℝ) := max 0 (v - c) - (if c≤s ∧ b≤v then v - c else 0)

/-- **A positive subsidy helps only up to one third.** Require a strictly positive
payment per trade, $0<s-b≤h$, with $h>0$. Both quotes lie in $[0,1]$. The supremum
of realized regret is $\max(1-s,b,s-b)$ (an endpoint supremum need not be attained).
Writing $g=\min(h,1/3)$, the unique minimax seller and buyer quotes are $(1+g)/2$ and
$(1-g)/2$, with worst loss $(1-g)/2$. Even unlimited money cannot remove the residual
one-third loss: widening the set that trades eventually causes inefficient exchanges.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, p. 284, concerns a voluntary
exchange. The quote frontier and its saturation point are proved here. -/
theorem frontier (h : ℝ) (fund : 0 < h) :
    let I := Set.Icc (0 : ℝ) 1; let R := fun s b => max (1 - s) (max b (s - b))
    let g := min h (1 / 3); let S := (1 + g) / 2; let B := (1 - g) / 2
    (∀ s ∈ I,∀ b ∈ I, b<s → IsLUB {x | ∃ c ∈ I,∃ v ∈ I, x=regret s b c v} (R s b)) ∧
      S ∈ I ∧ B ∈ I ∧ B<S ∧ S - B ≤ h ∧ R S B=B ∧
      ∀ s ∈ I,∀ b ∈ I, b<s → s - b≤h → B ≤ R s b ∧ (R s b=B ↔ s=S ∧ b=B) := by
  intro I R g S B
  have gz : 0 ≤ g := le_min fund.le (by norm_num)
  have gc : g ≤ 1 / 3 := min_le_right ..; have gh : g ≤ h := min_le_left ..
  have eq : S - B=g := by dsimp [S, B]; ring
  have sI : S ∈ I := by dsimp [I, S]; constructor <;> linarith only [gz, gc]
  have bI : B ∈ I := by dsimp [I, B]; constructor <;> linarith only [gz, gc]
  have atopt : R S B=B := by dsimp [R, S, B]; grind
  have spread : 0<g := lt_min fund (by norm_num)
  refine ⟨?_, sI, bI, by linarith only [eq, spread], eq ▸ gh, atopt, ?_⟩
  · intro s hs b hb _; constructor
    · rintro x ⟨c, hc, v, hv, rfl⟩; dsimp [regret, R, I] at *; split_ifs <;> grind
    · intro T upper
      have ub c (hc : c ∈ I) v (hv : v ∈ I) : regret s b c v ≤ T := upper ⟨c, hc, v, hv, rfl⟩
      have zz := ub 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
      have tz : 0 ≤ T := by simpa [regret] using zz
      have sb := ub s hs b hb
      have low : s - b ≤ T := by simp only [regret, le_refl, and_self, ite_true] at sb; grind
      refine max_le ?_ (max_le ?_ low)
      · by_contra! fail; let c := (s + (1 - T)) / 2
        have sc : s<c := by dsimp [c]; linarith
        have ci : c ∈ I := ⟨hs.1.trans sc.le, by dsimp [c]; linarith only [hs.2, tz]⟩
        have u := ub c ci 1 (by constructor <;> norm_num)
        simp [regret, not_le.mpr sc, max_eq_right (sub_nonneg.mpr ci.2)] at u
        dsimp [c] at u; linarith
      · by_contra! fail; let v := (T + b) / 2; have vb : v<b := by dsimp [v]; linarith
        have vi : v ∈ I := ⟨by dsimp [v]; linarith only [hb.1, tz], vb.le.trans hb.2⟩
        have u := ub 0 (by constructor <;> norm_num) v vi
        simp [regret, not_le.mpr vb, max_eq_right vi.1] at u; dsimp [v] at u; linarith
  · intro s _ b _ _ budget; have left := le_max_left (1 - s) (max b (s - b))
    have right := (le_max_left b (s - b)).trans (le_max_right (1 - s) _)
    have bad := (le_max_right b (s - b)).trans (le_max_right (1 - s) _)
    change _ ≤ R s b at left right bad
    rcases le_total h (1 / 3 : ℝ) with l|l
    all_goals dsimp only [B, S, g] at atopt ⊢
    · rw [min_eq_left l]; constructor
      · linarith only [left, right, budget]
      · constructor
        · intro e; constructor <;> linarith only [left, right, budget, e]
        · rintro ⟨rfl, rfl⟩; simpa only [min_eq_left l] using atopt
    · rw [min_eq_right l]; constructor
      · linarith only [left, right, bad]
      · constructor
        · intro e; constructor <;> linarith only [left, right, bad, e]
        · rintro ⟨rfl, rfl⟩; simpa only [min_eq_right l] using atopt

end MathlibExt.GameTheory.SubsidizedTradeRegret
