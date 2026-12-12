/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A quadratic forecast scored alongside a bounded event hedge -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HedgedQuadraticForecast

/-- **Worst-state wealth from a report and an event security.** Report $q$ for a binary
event, receive minus squared error, and buy $h$ units of a security that costs $p$ today
and pays one if the event occurs. Normalize the initial no-event wealth to zero, and let
initial event wealth be $1-D$. A negative trade sells securities. The objective is the
smaller terminal wealth, not expected score under a subjective probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, uses outcome-specific scores.
The worst-state objective with a tradable security is defined here. -/
def wealth (D p q h : ℝ) := min (-q ^ 2 - p * h) (1 - D - (1 - q) ^ 2 + (1 - p) * h)

/-- **Unique maximin report under a symmetric hedge limit.** For security price $0<p<1$
and hedge limit $K≥0$, define $L=(D-K)/2$, $H=(D+K)/2$ and suppose $0≤L≤H≤1$. Then
the best report is the price clipped to $[L,H]$. At that report $Q$ the unique optimal
trade is $D-2Q$, exactly equalizing the terminal wealths. Relative to unlimited hedging,
the worst-wealth loss is $(Q-p)^2$. Reports outside the equalization interval cannot
improve the guarantee by accepting unequal terminal wealths; equality in the maximum
requires the stated report and trade. The interval may consist of a single point.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, compares forecast payoffs.
The capped-security maximin report and loss are proved here. -/
theorem optimize (D p K : ℝ) (pr : p ∈ Set.Ioo 0 1) (limit : 0 ≤ K) :
    let L := (D - K) / 2; let H := (D + K) / 2; let Q := max L (min p H); let B := D - 2 * Q
    0 ≤ L → H ≤ 1 → Q ∈ Set.Icc 0 1 ∧ B ∈ Set.Icc (-K) K ∧
      wealth D p Q B=p ^ 2 - p * D - (Q - p) ^ 2 ∧ (∀ q h, q ∈ Set.Icc 0 1 → h ∈ Set.Icc (-K) K →
        wealth D p q h ≤ wealth D p Q B ∧ (wealth D p q h=wealth D p Q B ↔ q=Q ∧ h=B)) ∧
      IsGreatest {z | ∃ q ∈ Set.Icc 0 1,∃ h : ℝ, z=wealth D p q h} (p ^ 2 - p * D) := by
  intro L H Q B ln hu
  let E := fun q : ℝ => p ^ 2 - p * D - (q - p) ^ 2
  have lh : L ≤ H := by dsimp [L, H]; linarith
  have lq : L ≤ Q := le_max_left ..
  have qh : Q ≤ H := max_le lh (min_le_right ..)
  have diff q h : wealth D p q h=
      E q + min (-p * (h - (D - 2 * q))) ((1 - p) * (h - (D - 2 * q))) := by
    dsimp [wealth, E]; rw [add_min]; congr 1 <;> ring
  have equalW q : wealth D p q (D - 2 * q)=E q := by rw [diff]; simp
  have upper q h : wealth D p q h ≤ E q ∧ (wealth D p q h=E q ↔ h=D - 2 * q) := by
    rw [diff]; rcases lt_trichotomy h (D - 2 * q) with lt|eq|gt
    · have neg := mul_neg_of_pos_of_neg (sub_pos.mpr pr.2) (sub_neg.mpr lt)
      have bound := min_le_right (-p * (h - (D - 2 * q))) ((1 - p) * (h - (D - 2 * q))); grind
    · simp [eq]
    · have neg := mul_neg_of_neg_of_pos (neg_neg_of_pos pr.1) (sub_pos.mpr gt)
      have bound := min_le_left (-p * (h - (D - 2 * q))) ((1 - p) * (h - (D - 2 * q))); grind
  have within q (lo : L ≤ q) (hi : q ≤ H) : E q ≤ E Q ∧ (E q=E Q ↔ q=Q) := by
    by_cases same : q=Q
    · simp [same]
    · have strict : E q < E Q := by
        rcases lt_or_gt_of_ne same with h | h
        · have v : Q ≤ p := by dsimp [Q] at *; grind
          dsimp [E]; nlinarith only [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2 * p - q - Q)]
        · have v : p ≤ Q := by dsimp [Q] at *; grind
          dsimp [E]; nlinarith only [mul_pos (sub_pos.mpr h) (by linarith : 0 < q + Q - 2 * p)]
      exact ⟨strict.le, by grind⟩
  have atQ : wealth D p Q B=E Q := equalW Q
  refine ⟨⟨ln.trans lq, qh.trans hu⟩,⟨?_, ?_⟩, atQ, ?_, ?_⟩
  · dsimp [B, L, H] at *; linarith
  · dsimp [B, L, H] at *; linarith
  · intro q h qrange hr; rw [atQ]; obtain ⟨qn, qu⟩ := qrange; obtain ⟨hl, hh⟩ := hr
    rcases lt_or_ge q L with lo|lo
    · have w := min_le_right (-q ^ 2 - p * h) (1 - D - (1 - q) ^ 2 + (1 - p) * h)
      change wealth D p q h ≤ _ at w
      have strict : wealth D p q h < E L := by
        have z := mul_pos (sub_pos.mpr lo) (show 0 < 2 - L - q by linarith)
        dsimp [E, L] at *
        nlinarith only [w, z, mul_nonneg (sub_nonneg.mpr pr.2.le) (sub_nonneg.mpr hh)]
      have lt := strict.trans_le (within L le_rfl lh).1; exact ⟨lt.le, by grind⟩
    · rcases le_or_gt q H with hi|hi
      · obtain ⟨a, b⟩ := upper q h; obtain ⟨c, d⟩ := within q lo hi
        refine ⟨a.trans c,⟨fun e => ?_, ?_⟩⟩
        · have eq := d.mp (by linarith)
          exact ⟨eq, by dsimp [B]; rw [← eq]; exact b.mp (by linarith)⟩
        · rintro ⟨rfl, rfl⟩; exact atQ
      · have w := min_le_left (-q ^ 2 - p * h) (1 - D - (1 - q) ^ 2 + (1 - p) * h)
        change wealth D p q h ≤ _ at w
        have strict : wealth D p q h < E H := by
          have z := mul_pos (sub_pos.mpr hi) (show 0 < q + H by linarith)
          dsimp [E, H] at *; nlinarith only [w, z, mul_nonneg pr.1.le (sub_nonneg.mpr hl)]
        have lt := strict.trans_le (within H lh le_rfl).1; exact ⟨lt.le, by grind⟩
  · constructor
    · exact ⟨p,⟨pr.1.le, pr.2.le⟩, D - 2 * p, by rw [equalW]; dsimp [E]; ring⟩
    · rintro _ ⟨q, _, h, rfl⟩; have z := (upper q h).1; dsimp [E] at z; linarith [sq_nonneg (q - p)]

end MathlibExt.GameTheory.HedgedQuadraticForecast
