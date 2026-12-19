/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Entry with and without sharing the gains -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnanimousEntryGap

/-- **Gains of two entrant standards relative to the incumbent.** A fraction $t$ of
users adopts either new standard, with fraction $p$ of these adopting the first one.
An entrant meeting an incumbent loses one; meeting the same new standard gives zero.
Meeting the other gives the first standard one and the second standard $K$. Meetings
are independent population draws. The established standard's benchmark gain is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares actions by
payoff. The two market standards and their interaction returns are defined here. -/
def gains (K t p : ℝ) : ℝ × ℝ := (-(1 - t) + t * (1 - p),-(1 - t) + K * t * p)

/-- **Positive pooled entry gains can precede unanimous profitability by any factor.**
For any prescribed market share $0<q<1/2$ choose a single compatibility return $K>1$.
At $q$ an evenly divided entrant group has gains left over after compensating its
losing side. Without such transfers no composition can give both sides strictly
positive returns until total share exceeds $(K+1)/(2K+1)>1/2$. At that threshold
only one composition makes both willing even weakly, and both then break even.
The market and its rewards are fixed throughout the comparison across shares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns preferences
among feasible actions. The difference between pooled and unanimous entry is proved here. -/
theorem separation (q : ℝ) (early : q ∈ Set.Ioo 0 (1 / 2)) :
    ∃ K : ℝ, 1<K ∧ let T := (K + 1) / (2 * K + 1); let P := 1 / (K + 1)
      (gains K q (1 / 2)).1<0 ∧ 0<(gains K q (1 / 2)).1 + (gains K q (1 / 2)).2 ∧
      1 / 2<T ∧ T<1 ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∃ p ∈ Set.Ioo (0 : ℝ) 1, 0<(gains K t p).1 ∧ 0<(gains K t p).2) ↔ T<t) ∧
      (∀ p : ℝ, (0≤(gains K T p).1 ∧ 0≤(gains K T p).2) ↔ p=P) ∧
      gains K T P=(0, 0) := by
  let K := 4 / q; have qp := early.1; have kq : K * q=4 := div_mul_cancel₀ _ qp.ne'
  have big : 1<K := (lt_div_iff₀ qp).2 (by linarith only [early.2])
  refine ⟨K, big, ?_⟩; intro T P
  have kd : 0<2 * K + 1 := by linarith
  have kp : 0<K + 1 := by linarith
  have tD : T * (2 * K + 1)=K + 1 := div_mul_cancel₀ _ kd.ne'
  have pD : P * (K + 1)=1 := div_mul_cancel₀ _ kp.ne'
  have lo : 1 / 2<T := (lt_div_iff₀ kd).2 (by linarith)
  have hi : T<1 := (div_lt_one kd).2 (by linarith)
  have tp : 0<T := by linarith only [lo]
  have pp : P ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr kp, (div_lt_one kp).2 (by linarith)⟩
  have zero : gains K T P=(0, 0) := by
    apply Prod.ext <;> dsimp [gains, T, P] <;> field_simp <;> ring
  have z1 := congrArg Prod.fst zero; have z2 := congrArg Prod.snd zero
  dsimp [gains] at z1 z2
  refine ⟨by dsimp [gains]; linarith only [early.2], by dsimp [gains]; nlinarith only [kq, qp],
    lo, hi, ?_, ?_, zero⟩
  · intro t ht; constructor
    · rintro ⟨p, _, a, b⟩; dsimp [gains] at a b; apply (div_lt_iff₀ kd).2
      nlinarith only [mul_pos (show 0<K by linarith) a, b]
    · intro later; refine ⟨P, pp, ?_, ?_⟩ <;> dsimp [gains]
      · nlinarith only [z1, mul_pos (sub_pos.mpr later) (show 0<2 - P by linarith only [pp.2])]
      · nlinarith only [z2, mul_pos (sub_pos.mpr later)
          (show 0<1 + K * P by nlinarith only [mul_pos (show 0<K by linarith) pp.1])]
  · intro p; constructor
    · rintro ⟨a, b⟩; dsimp [gains] at a b; rcases lt_trichotomy p P with l|e|g
      · nlinarith only [b, z2, mul_pos (mul_pos (show 0<K by linarith) tp) (sub_pos.mpr l)]
      · exact e
      · nlinarith only [a, z1, mul_pos tp (sub_pos.mpr g)]
    · rintro rfl; rw [zero]; exact ⟨le_rfl, le_rfl⟩

end MathlibExt.GameTheory.UnanimousEntryGap
