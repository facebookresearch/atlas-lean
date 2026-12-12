/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Directional transfer prices for sharing two stores' inventory -/

@[expose] public section
namespace MathlibExt.GameTheory.TransshipmentPriceSpread

/-- **First store's gain over keeping its own stock.** Let $X$ be its expected outbound
units covering the other's shortages, $Y$ its expected inbound units. A unit that can
be shipped has common gain $h>0$ over salvage after all real costs. Subtract the common
salvage value from both invoice prices. At outbound premium $u$ and inbound premium
$v$ the first store gets $u$ per outbound unit and $h-v$ per inbound unit. Premiums
between zero and $h$ leave both sender and receiver willing to carry out a transfer.
The transfer quantities are fixed when choosing prices; no demand independence is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, pp. 210–211, compares a trade
with outside alternatives. The two-store transfer account is defined here. -/
def share (X Y h u v : ℝ) := X * u + Y * (h - v)

/-- **The smaller traffic flow sets the price of unequal invoice rates.** For positive
$X,Y,h$, put $m=\min(X,Y)$ and $M=\max(X,Y)$. Under the cap $|u-v|≤d$, $0≤d≤h$, the
set of attainable first-store gains is exactly $[m(h-d),Mh+md]$. No spread is needed
for a target between $mh$ and $Mh$. For any target $G$ between zero and total gain
$(X+Y)h$, the least feasible spread is the larger of zero, $(mh-G)/m$ and $(G-Mh)/m$.
At equal flows a common price cannot change either store's gain, whereas unequal prices
can implement every split with a sufficiently large cap. Zero or negative real transfers
are not needed to achieve the endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, pp. 210–211, concerns trade
and surplus division. The reciprocal invoice range and minimum spread are derived here. -/
theorem frontier (X Y h : ℝ) (outbound : 0 < X) (inbound : 0 < Y) (unit : 0 < h) :
    let m := min X Y; let M := max X Y; let L := m * h; let H := M * h
    let ok := fun d u v : ℝ => u ∈ Set.Icc 0 h ∧ v ∈ Set.Icc 0 h ∧ |u - v| ≤ d
    let gains := fun d => {G | ∃ u v, ok d u v ∧ share X Y h u v=G}
    (∀ d ∈ Set.Icc (0 : ℝ) h, gains d=Set.Icc (L - m * d) (H + m * d)) ∧
      (∀ G ∈ Set.Icc 0 ((X + Y) * h), IsLeast {d | d ∈ Set.Icc 0 h ∧ G ∈ gains d}
        (max 0 (max (L - G) (G - H)) / m)) ∧
      (L=H ↔ X=Y) := by
  intro m M L H ok gains
  have mp : 0 < m := lt_min outbound inbound
  have ord : L ≤ H := mul_le_mul_of_nonneg_right (min_le_max ..) unit.le
  have sum : L + H=(X + Y) * h := by
    dsimp [L, H, m, M]; rcases le_total X Y with le|le <;> simp [le] <;> ring
  have endpoints d (dd : d ∈ Set.Icc (0 : ℝ) h) :
      (∃ u v, ok d u v ∧ share X Y h u v=L - m * d) ∧
      (∃ u v, ok d u v ∧ share X Y h u v=H + m * d) := by
    rcases le_total X Y with xy|yx
    · dsimp [L, H, m, M]; rw [min_eq_left xy, max_eq_right xy]
      refine ⟨⟨h - d, h, by dsimp [ok]; rw [abs_le]; constructor <;> grind [dd.1, dd.2],
          by dsimp [share]; ring⟩,
        ⟨d, 0, by dsimp [ok]; rw [abs_le]; constructor <;> grind [dd.1, dd.2],
          by dsimp [share]; ring⟩⟩
    · dsimp [L, H, m, M]; rw [min_eq_right yx, max_eq_left yx]
      refine ⟨⟨0, d, by dsimp [ok]; rw [abs_le]; constructor <;> grind [dd.1, dd.2],
          by dsimp [share]; ring⟩,
        ⟨h, h - d, by dsimp [ok]; rw [abs_le]; constructor <;> grind [dd.1, dd.2],
          by dsimp [share]; ring⟩⟩
  have image d (dd : d ∈ Set.Icc (0 : ℝ) h) : gains d=Set.Icc (L - m * d) (H + m * d) := by
    ext G; constructor
    · rintro ⟨u, v,⟨bu, bv, gap⟩, rfl⟩; rw [abs_le] at gap; dsimp [share, L, H, m, M]
      rcases le_total X Y with xy|yx
      · rw [min_eq_left xy, max_eq_right xy]; constructor <;>
          nlinarith only [mul_nonneg (sub_nonneg.mpr xy) bv.1,
            mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr bv.2),
            mul_nonneg outbound.le (sub_nonneg.mpr gap.1),
            mul_nonneg outbound.le (sub_nonneg.mpr gap.2)]
      · rw [min_eq_right yx, max_eq_left yx]; constructor <;>
          nlinarith only [mul_nonneg (sub_nonneg.mpr yx) bu.1,
            mul_nonneg (sub_nonneg.mpr yx) (sub_nonneg.mpr bu.2),
            mul_nonneg inbound.le (sub_nonneg.mpr gap.1),
            mul_nonneg inbound.le (sub_nonneg.mpr gap.2)]
    · rintro ⟨gl, gh⟩; obtain ⟨⟨u, v, lo, e⟩,⟨U, V, hi, f⟩⟩ := endpoints d dd
      by_cases same : H + m * d=L - m * d
      · exact ⟨u, v, lo, by linarith only [same, e, gl, gh]⟩
      · let w := (G - (L - m * d)) / ((H + m * d) - (L - m * d))
        have span : 0 < (H + m * d) - (L - m * d) := by
          rcases lt_or_eq_of_le (gl.trans gh) with l|l
          · exact sub_pos.mpr l
          · exact (same l.symm).elim
        have bounds : w ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr gl) span.le,
          (div_le_one span).2 (by linarith)⟩
        have z := div_mul_cancel₀ (G - (L - m * d)) span.ne'; change w * (_ - _)=_ at z
        let blend := fun a b : ℝ => (1 - w) * a + w * b
        have mix {a b c t : ℝ} (ac : a ≤ c) (bt : b ≤ t) : blend a b ≤ blend c t := by
          dsimp [blend]; exact add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr bounds.2))
            (mul_le_mul_of_nonneg_left bt bounds.1)
        have cons x : blend x x=x := by dsimp [blend]; ring
        have box {a b : ℝ} (l : a ∈ Set.Icc 0 h) (r : b ∈ Set.Icc 0 h) : blend a b ∈ Set.Icc 0 h :=
          ⟨cons 0 ▸ mix l.1 r.1, cons h ▸ mix l.2 r.2⟩
        refine ⟨blend u U, blend v V,⟨box lo.1 hi.1, box lo.2.1 hi.2.1, ?_⟩, ?_⟩
        · rw [abs_le]; have a := abs_le.mp lo.2.2; have b := abs_le.mp hi.2.2
          have l := mix a.1 b.1; have r := mix a.2 b.2; dsimp [blend] at *
          constructor <;> linarith only [l, r]
        · dsimp [blend, share] at e f ⊢; linear_combination (1 - w) * e + w * f + z
  refine ⟨image, ?_, ?_⟩
  · intro G good; let K := max 0 (max (L - G) (G - H)); have nk : 0 ≤ K := le_max_left ..
    have cap : K ≤ m * h := by dsimp [K]; apply max_le (mul_nonneg mp.le unit.le); apply max_le <;>
                              dsimp [L, H] at sum ⊢ <;> linarith [good.1, good.2]
    have dz : K / m ∈ Set.Icc 0 h := ⟨div_nonneg nk mp.le,
      (div_le_iff₀ mp).2 (by linarith only [cap])⟩
    have id := div_mul_cancel₀ K mp.ne'; refine ⟨⟨dz, ?_⟩, ?_⟩
    · rw [image _ dz]; have a : L - G ≤ K := (le_max_left ..).trans (le_max_right ..)
      have b : G - H ≤ K := (le_max_right ..).trans (le_max_right ..)
      constructor <;> linarith only [id, a, b]
    · intro d ok; obtain ⟨db, gg⟩ := ok; rw [image d db] at gg; apply (div_le_iff₀ mp).2
      apply max_le (mul_nonneg db.1 mp.le); apply max_le <;> linarith [gg.1, gg.2]
  · dsimp [L, H, m, M]; rw [mul_left_inj' unit.ne']; grind

end MathlibExt.GameTheory.TransshipmentPriceSpread
