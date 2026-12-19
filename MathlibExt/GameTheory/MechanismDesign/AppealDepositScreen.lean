/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Liability, adjudication costs, and separating appeal deposits -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AppealDepositScreen

/-- **Expected saving from contesting a citation.** A challenger pays filing cost $c$ and
lodges deposit $d$. Reversal, with public frequency $s$, cancels fine $F$ and returns the
deposit. Otherwise fine and deposit are both lost. The deposit is not a filing fee.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.4, p. 76, models parking fines.
The reversal and deposit rule is defined here. -/
def saving (F c d s : ℝ) := F - (c + (1 - s) * (F + d))

/-- **A self-financing deposit has a strict fine threshold.** Public reversal rates
satisfy $0<v<i<1$ for invalid and valid challengers respectively. Both incur cost
$c>0$; hearings cost $k>0$ each. A challenger indifferent to paying the fine does not
appeal. With only valid challenges filed, the forfeited deposits cover hearings if
$(1-i)d≥k$. For any fine the feasible deposits form $[L,U)$ where
$L=\max(k/(1-i),(vF-c)/(1-v))$ and $U=(iF-c)/(1-i)$. This interval is nonempty exactly
when $F>(c+k)/i$. Within it, the funding constraint sets the minimum until the fine
passes $(c+(1-v)k/(1-i))/v$, after which discouraging invalid challenges sets it.
At the first threshold the funding deposit leaves a valid challenger indifferent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.4, p. 76, describes inspection.
The financing and challenge separation thresholds are derived here. -/
theorem screen (c k i v : ℝ) (filing : 0 < c) (hearing : 0 < k) (vp : 0 < v)
    (better : v < i) (under : i < 1) :
    let K := k / (1 - i); let B := fun F : ℝ => (v * F - c) / (1 - v)
    let U := fun F : ℝ => (i * F - c) / (1 - i); let T := (c + k) / i
    let P := (c + (1 - v) * K) / v
    let ok := fun F d => 0 ≤ d ∧ k ≤ (1 - i) * d ∧ saving F c d v ≤ 0 ∧ 0 < saving F c d i
    (∀ F d, ok F d ↔ d ∈ Set.Ico (max K (B F)) (U F)) ∧
      (∀ F, (∃ d, ok F d) ↔ T < F) ∧ T < P ∧ (∀ F, B F ≤ K ↔ F ≤ P) ∧
      saving T c K i=0 := by
  intro K B U T P ok
  have ip := vp.trans better; have zi := sub_pos.mpr under
  have zv := sub_pos.mpr (better.trans under)
  have kp : 0 < K := div_pos hearing zi
  have ek : K * (1 - i)=k := div_mul_cancel₀ _ zi.ne'
  have et : T * i=c + k := div_mul_cancel₀ _ ip.ne'
  have ep : P * v=c + (1 - v) * K := div_mul_cancel₀ _ vp.ne'
  have char F d : ok F d ↔ d ∈ Set.Ico (max K (B F)) (U F) := by
    dsimp only [ok, B, U, K, saving]
    rw [Set.mem_Ico, max_le_iff, div_le_iff₀ zi, div_le_iff₀ zv, lt_div_iff₀ zi]
    constructor
    · rintro ⟨_, fund, inv, val⟩; exact ⟨⟨by linarith only [fund], by linarith only [inv]⟩,
          by linarith only [val]⟩
    · rintro ⟨⟨fund, inv⟩, val⟩
      have dn : 0 < d := pos_of_mul_pos_left (hearing.trans_le fund) zi.le
      exact ⟨dn.le, by linarith only [fund], by linarith only [inv], by linarith only [val]⟩
  have floor F : K < U F ↔ T < F := by
    rw [show (K < U F) ↔ _ from lt_div_iff₀ zi, show (T < F) ↔ _ from div_lt_iff₀ ip]
    constructor <;> intro h <;> linarith only [h, ek]
  have strict F (large : T < F) : B F < U F := by
    have first := (div_lt_iff₀ ip).1 large; have fc : c < F := by
      by_contra! le; linarith only [first, mul_le_mul_of_nonneg_right le ip.le,
        mul_lt_mul_of_pos_left under filing, hearing]
    apply (div_lt_div_iff₀ zv zi).2; nlinarith only [mul_pos (sub_pos.mpr better) (sub_pos.mpr fc)]
  have binds F : B F ≤ K ↔ F ≤ P := by
    rw [show (B F ≤ K) ↔ _ from div_le_iff₀ zv, show (F ≤ P) ↔ _ from le_div_iff₀ vp]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨char, ?_, ?_, binds, ?_⟩
  · intro F; constructor
    · rintro ⟨d, h⟩; obtain ⟨lo, hi⟩ := (char _ _).1 h
      exact (floor _).1 (((le_max_left ..).trans lo).trans_lt hi)
    · intro h; exact ⟨_, (char _ _).2 ⟨le_rfl, max_lt ((floor _).2 h) (strict _ h)⟩⟩
  · have tpos : 0 < T := div_pos (add_pos filing hearing) ip
    apply (lt_div_iff₀ vp).2
    nlinarith only [et, ek, mul_pos (sub_pos.mpr better) tpos, mul_pos (sub_pos.mpr better) kp]
  · dsimp [saving]; linarith only [et, ek]

end MathlibExt.GameTheory.AppealDepositScreen
