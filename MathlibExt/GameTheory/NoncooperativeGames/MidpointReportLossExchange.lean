/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Losses under a lottery between midpoint and unilateral scheduling -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MidpointReportLossExchange

/-- **Expected squared scheduling loss for one party.** Two reports $a,b$ lie in
$[0,1]$. With probability $r$ one of the two reported dates is used with equal
chances; otherwise the meeting occurs halfway between them. A party with ideal
$t$ is charged squared distance to the actual meeting, not squared distance to
its expected date. Neither party pays a filing fee.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
alternatives. The randomized scheduling procedure is specified here. -/
def loss (r t a b : ℝ) := r * ((a - t) ^ 2 + (b - t) ^ 2) / 2 + (1 - r) * ((a + b) / 2 - t) ^ 2

/-- **More unilateral scheduling can exchange losses even when total loss stays fixed.**
Let the ideals be zero and $0<t<1$. At every lottery probability $r$ in the unit
interval the sole pure equilibrium reports zero and $y=\min(1,2t/(1+r))$. Their
combined expected loss is $t^2-\max(0,2t-1-r)/2$. Above the saturation boundary
$r≥2t-1$ it stays exactly $t^2$, even though the first party's loss strictly falls
as $r$ increases. Over the full probability interval the first party fares worst
at the unique probability $\max(0,2t-1)$: its loss rises up to that point whenever
the second report is capped and falls strictly afterward. The endpoints are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
returns. The equilibrium and loss comparison are derived here. -/
theorem exchange (t : ℝ) (ideal : t ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let Y := fun r : ℝ => min 1 (2 * t / (1 + r))
    let C := fun r => loss r 0 0 (Y r); let D := max 0 (2 * t - 1)
    let eq := fun r a b => a ∈ I ∧ b ∈ I ∧ (∀ z ∈ I, loss r 0 a b≤loss r 0 z b) ∧
      ∀ z ∈ I, loss r t a b≤loss r t a z
    D ∈ I ∧ (∀ r ∈ I,∀ a b, eq r a b ↔ a=0 ∧ b=Y r) ∧
      (∀ r ∈ I, C r + loss r t 0 (Y r)=t ^ 2 - max 0 (2 * t - 1 - r) / 2) ∧
      (∀ r ∈ I,∀ s ∈ I, r<s → ((s≤D → C r<C s) ∧ (D≤r → C s<C r))) ∧
      ∀ r ∈ I, C r≤C D ∧ (C r=C D ↔ r=D) := by
  intro I Y C D eq; have tp := ideal.1; have tl := ideal.2
  have DI : D ∈ I := ⟨le_max_left .., max_le zero_le_one (by linarith)⟩
  have den r (h : r ∈ I) : 0<1 + r := by linarith only [h.1]
  have yi r (h : r ∈ I) : Y r ∈ I :=
    ⟨le_min zero_le_one (div_nonneg (by positivity) (den r h).le), min_le_left ..⟩
  have first r (h : r ∈ I) a b (an : 0≤a) (bn : 0≤b) :
      loss r 0 0 b≤loss r 0 a b ∧ (loss r 0 a b≤loss r 0 0 b → a=0) := by
    have gap : 4 * (loss r 0 a b - loss r 0 0 b)=(1 + r) * a ^ 2 + 2 * a * b * (1 - r) := by
      dsimp [loss]; ring
    have pos := mul_nonneg (mul_nonneg an bn) (sub_nonneg.mpr h.2)
    exact ⟨by nlinarith only [gap, pos, mul_nonneg (den r h).le (sq_nonneg a)], fun e => by
      by_contra nz; nlinarith only [gap, pos, e, mul_pos (den r h) (sq_pos_of_ne_zero nz)]⟩
  have second r (h : r ∈ I) z (hz : z ∈ I) : loss r t 0 (Y r)≤loss r t 0 z ∧
      (loss r t 0 z≤loss r t 0 (Y r) → z=Y r) := by
    have gap : 4 * (loss r t 0 z - loss r t 0 (Y r))=(1 + r) * (z - Y r) ^ 2+
        2 * (z - Y r) * ((1 + r) * Y r - 2 * t) := by dsimp [loss]; ring
    have pos : 0≤(z - Y r) * ((1 + r) * Y r - 2 * t) := by
      rcases le_total (1 + r) (2 * t) with lo|hi
      · rw [show Y r=1 from min_eq_left ((le_div_iff₀ (den r h)).2 (by linarith))]
        apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2); linarith only [lo]
      · rw [show Y r=2 * t / (1 + r) from min_eq_right ((div_le_one (den r h)).2 hi),
          mul_div_cancel₀ _ (den r h).ne', sub_self, mul_zero]
    refine ⟨by nlinarith only [gap, pos, mul_nonneg (den r h).le (sq_nonneg (z - Y r))], ?_⟩
    intro eq; by_contra no
    nlinarith only [gap, pos, eq, mul_pos (den r h) (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
  have val r : C r=(1 + r) * (Y r) ^ 2 / 4 := by dsimp [C, loss]; ring
  have low r (hr : r ∈ I) (lo : r≤2 * t - 1) : Y r=1 :=
    min_eq_left ((le_div_iff₀ (den r hr)).2 (by linarith only [lo]))
  have high r (hr : r ∈ I) (hi : 2 * t - 1≤r) : Y r=2 * t / (1 + r) :=
    min_eq_right ((div_le_one (den r hr)).2 (by linarith only [hi]))
  have dec r (hr : r ∈ I) (hi : 2 * t - 1≤r) : C r=t ^ 2 / (1 + r) := by
    rw [val, high r hr hi]; field_simp [(den r hr).ne']; ring
  have slopes r (hr : r ∈ I) s (hs : s ∈ I) (lt : r<s) :
      (s≤D → C r<C s) ∧ (D≤r → C s<C r) := by
    constructor
    · intro sd; rcases le_max_iff.mp sd with z|zz
      · linarith only [hr.1, z, lt]
      · rw [val, val, low r hr (lt.le.trans zz), low s hs zz]; linarith only [lt]
    · intro dr; have l := (le_max_right 0 (2 * t - 1)).trans dr
      rw [dec _ hr l, dec _ hs (l.trans lt.le)]
      exact div_lt_div_of_pos_left (sq_pos_of_pos tp) (den r hr) (by linarith only [lt])
  refine ⟨DI, ?_, ?_, slopes, ?_⟩
  · intro r hr a b; constructor
    · rintro ⟨ha, hb, f, g⟩; have z := (first r hr a b ha.1 hb.1).2 (f 0 ⟨le_rfl, zero_le_one⟩)
      subst a; exact ⟨rfl, (second r hr b hb).2 (g _ (yi r hr))⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, zero_le_one⟩, yi _ hr,
        fun z hz => (first r hr z _ hz.1 (yi _ hr).1).1, fun z hz => (second r hr z hz).1⟩
  · intro r hr; rcases le_total r (2 * t - 1) with lo|hi
    · rw [val, low r hr lo, max_eq_right (by linarith only [lo])]; dsimp [loss]; ring
    · rw [val, high r hr hi, max_eq_left (by linarith only [hi])]; dsimp [loss]
      field_simp [(den r hr).ne']; ring
  · intro r hr; rcases lt_trichotomy r D with l|e|g
    · have s := (slopes r hr D DI l).1 le_rfl; exact ⟨s.le, iff_of_false s.ne l.ne⟩
    · subst r; simp
    · have s := (slopes D DI r hr g).2 le_rfl; exact ⟨s.le, iff_of_false s.ne g.ne'⟩

end MathlibExt.GameTheory.MidpointReportLossExchange
