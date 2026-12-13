/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Incentives to follow independently corrupted duty notices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NoisyDutyRoster

/-- **Gain from acting after a duty notice, weighted by that notice's probability.**
Exactly one of two volunteers is assigned to act; the first is selected with
probability $p$. Each addressee's notice is independently reversed with error
probability $e$. Both receive one unit of service when anyone acts; acting costs
$c$. If the other person follows the notice, acting rather than staying home has
gain equal to the chance of being pivotal minus cost. The Boolean selects an alert
or a stay-home notice. Use $1-p$ for the other volunteer's assignment probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, treats random
strategy choices. The privately corrupted duty notices are specified here. -/
def gain (e c p : ℝ) (alert : Bool) :=
  p * (if alert then 1 - e else e) * (1 - e - c) + (1 - p) * (if alert then e else 1 - e) * (e - c)

/-- **A noisy roster can lose credibility even when its assignment bias is adjustable.**
Assume an error probability strictly between zero and one half, and an action cost
strictly between one half and one. Both volunteers prefer following each of their
two notices, allowing ties, exactly for assignment probabilities between $T$ and
$1-T$, where $T=e(c-e)/((1-2e)(1-c))$. Such a roster exists exactly when
$c≤(1-e)²+e²$. At equality a fair assignment is the only one that works. Strict
obedience of both notices by both people is achievable exactly below that boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the mixed
strategy setting. The sharp implementability criterion for these notices is derived here. -/
theorem credible (e c : ℝ) (noise : e ∈ Set.Ioo 0 (1 / 2)) (cost : c ∈ Set.Ioo (1 / 2) 1) :
    let T := e * (c - e) / ((1 - 2 * e) * (1 - c)); let H := (1 - e) ^ 2 + e ^ 2
    let weak := fun p : ℝ => p ∈ Set.Icc 0 1 ∧
      ∀ q, q=p ∨ q=1 - p → 0≤gain e c q true ∧ gain e c q false≤0
    let strict := fun p : ℝ => p ∈ Set.Icc 0 1 ∧
      ∀ q, q=p ∨ q=1 - p → 0<gain e c q true ∧ gain e c q false<0
    (∀ p, weak p ↔ T≤p ∧ p≤1 - T) ∧ ((∃ p, weak p) ↔ c≤H) ∧
      (c=H → ∀ p, weak p ↔ p=1 / 2) ∧ ((∃ p, strict p) ↔ c<H) := by
  intro T H weak strict
  let k := (1 - 2 * e) * (1 - c); let b := e * (c - e)
  have ep := noise.1; have eh := noise.2; have ch := cost.1; have ct := cost.2
  have kp : 0<k := mul_pos (by linarith) (sub_pos.mpr ct)
  have bp : 0<b := mul_pos ep (by linarith); have tp : 0<T := div_pos bp kp
  have eq : T * k=b := div_mul_cancel₀ _ kp.ne'
  have on p : gain e c p true=p * k - b := by dsimp [gain, k, b]; ring
  have off p (p0 : 0≤p) (p1 : p≤1) (other : 0≤gain e c (1 - p) true) : gain e c p false<0 := by
    have z : gain e c p false + gain e c (1 - p) true=
        (1 - 2 * c) * (p * e + (1 - p) * (1 - e)) := by dsimp [gain]; ring
    have chance : 0<p * e + (1 - p) * (1 - e) := by
      have l := mul_nonneg (sub_nonneg.mpr p1) (show 0≤1 - 2 * e by linarith)
      nlinarith only [l, ep]
    nlinarith only [z, other, mul_neg_of_neg_of_pos (show 1 - 2 * c<0 by linarith) chance]
  have sign p : 0≤gain e c p true ↔ T≤p := by
    rw [on, sub_nonneg,← eq]; exact mul_le_mul_iff_of_pos_right kp
  have edge : k - 2 * b=H - c := by dsimp [k, b, H]; ring
  have interval p : weak p ↔ T≤p ∧ p≤1 - T := by
    constructor
    · rintro ⟨_, w⟩; have a := (sign p).1 (w _ (Or.inl rfl)).1
      have v := (sign (1 - p)).1 (w _ (Or.inr rfl)).1; exact ⟨a, by linarith⟩
    · rintro ⟨l, r⟩; have p0 : 0≤p := tp.le.trans l; have p1 : p≤1 := by linarith
      have left := (sign p).2 l; have right := (sign (1 - p)).2 (by linarith)
      refine ⟨⟨p0, p1⟩, ?_⟩; rintro q (rfl|rfl)
      · exact ⟨left, (off _ p0 p1 right).le⟩
      · refine ⟨right, (off _ (by linarith) (by linarith) ?_).le⟩; simpa using left
  have half : T≤1 / 2 ↔ c≤H := by
    change b / k≤1 / 2 ↔ _; rw [div_le_iff₀ kp]; constructor <;> intro h <;> linarith only [edge, h]
  refine ⟨interval,⟨?_, ?_⟩, ?_,⟨?_, ?_⟩⟩
  · rintro ⟨p, h⟩; obtain ⟨l, r⟩ := (interval p).1 h; exact half.1 (by linarith)
  · intro h; have l := half.2 h; exact ⟨1 / 2, (interval _).2 ⟨l, by linarith⟩⟩
  · intro tie p; have t : T=1 / 2 := by
      apply mul_right_cancel₀ kp.ne'; linarith only [edge, eq, tie]
    rw [interval, t]; constructor
    · rintro ⟨l, r⟩; linarith
    · rintro rfl; norm_num
  · rintro ⟨p, _, w⟩; have l := (w p (Or.inl rfl)).1; have r := (w (1 - p) (Or.inr rfl)).1
    rw [on] at l r; nlinarith only [edge, l, r]
  · intro below; have g : 0<gain e c (1 / 2) true := by rw [on]; linarith only [edge, below]
    have stay : gain e c (1 / 2) false<0 :=
      off _ (by norm_num) (by norm_num) (by norm_num; exact g.le)
    refine ⟨1 / 2,⟨by norm_num, by norm_num⟩, ?_⟩; rintro q (rfl|rfl)
    · exact ⟨g, stay⟩
    · norm_num; exact ⟨g, stay⟩

end MathlibExt.GameTheory.NoisyDutyRoster
