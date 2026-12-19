/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Retraction after learning the outcome of a forecast -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForecastRetraction

/-- **Expected charge on a retractable binary forecast.** For real numbers $a, b, p, q$, the
charge is $(1 - p)\min(q^2, a) + p\min((1 - q)^2, b)$. When $q \in [0, 1]$ is a report and
$p \in [0, 1]$ is the chance that the event occurs (outcome one), this is the expected cost
when, after observing the outcome, the forecaster pays the lower of the squared forecast
error and that outcome's retraction fee: $a$ on outcome zero and $b$ on outcome one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 16.3, p. 294, discusses binary quadratic
scoring. The option to withdraw and its two fees are defined here. -/
def charge (a b p q : ℝ) := (1 - p) * min (q ^ 2) a + p * min ((1 - q) ^ 2) b

/-- **Truth and the two certain reports are the only possible optimal choices.**
Let both retraction fees be positive and at most one and let $0<p<1$. A report $x$ is
optimal at $p$ when $x \in [0, 1]$ minimizes $q \mapsto$ `charge a b p q` over
$q \in [0, 1]$. Compute the
three costs $p(1-p),pb,(1-p)a$. Each of the reports $p,0,1$ is optimal exactly
when its corresponding cost attains their minimum, including ties. Thus truth
survives at all probabilities of a closed interval $[l,h]$ interior to the unit
interval precisely when $a≥h$ and $b≥1-l$. These claims allow withdrawal even for a
report made truthfully.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 16.3, p. 294, gives the quadratic
scoring setting. The optimum with outcome-contingent withdrawal is derived here. -/
theorem reports (a b : ℝ) (pa : a ∈ Set.Ioc (0 : ℝ) 1) (pb : b ∈ Set.Ioc (0 : ℝ) 1) :
    let I := Set.Icc (0 : ℝ) 1; let J := Set.Ioo (0 : ℝ) 1
    let best := fun p x => x ∈ I ∧ ∀ q ∈ I, charge a b p x≤charge a b p q
    (∀ p ∈ J, let T := p * (1 - p); let Z := p * b; let U := (1 - p) * a; let m := min T (min Z U)
      ∀ x, best p x ↔ (x=p ∧ T=m) ∨ (x=0 ∧ Z=m) ∨ (x=1 ∧ U=m)) ∧
      ∀ l h : ℝ, 0<l → l≤h → h<1 → ((∀ p ∈ Set.Icc l h, best p p) ↔ h≤a ∧ 1 - l≤b) := by
  intro I J best
  have solve p (pp : p ∈ J) : let T := p * (1 - p); let Z := p * b; let U := (1 - p) * a
      let m := min T (min Z U)
      ∀ x, best p x ↔ (x=p ∧ T=m) ∨ (x=0 ∧ Z=m) ∨ (x=1 ∧ U=m) := by
    intro T Z U m; have h0 := pp.1; have h1 := pp.2; have hp := sub_pos.mpr h1
    have mt : m≤T := min_le_left ..
    have mz : m≤Z := (min_le_right ..).trans (min_le_left ..)
    have mu : m≤U := (min_le_right ..).trans (min_le_right ..)
    have at0 : charge a b p 0=Z := by dsimp [charge, Z]; simp [pa.1.le, pb.2]
    have at1 : charge a b p 1=U := by dsimp [charge, U]; simp [pb.1.le, pa.2]
    have raw x : (1 - p) * x ^ 2 + p * (1 - x) ^ 2=T + (x - p) ^ 2 := by dsimp [T]; ring
    have truthful : charge a b p p≤T := by
      dsimp [charge]; have l := mul_le_mul_of_nonneg_left (min_le_left (p ^ 2) a) hp.le
      have r := mul_le_mul_of_nonneg_left (min_le_left ((1 - p) ^ 2) b) h0.le
      nlinarith only [raw p, l, r]
    have test x : m≤charge a b p x ∧ (charge a b p x=m →
        (x=p ∧ T=m) ∨ (x=0 ∧ Z=m) ∨ (x=1 ∧ U=m)) := by
      dsimp only [charge]; rw [min_def, min_def]; split_ifs
      · rw [raw]; refine ⟨by nlinarith only [mt, sq_nonneg (x - p)], ?_⟩; intro e; left
        have v : x=p := by
          by_contra ne; nlinarith only [e, mt, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        exact ⟨v, by rw [v] at e; linarith only [e]⟩
      · change m≤(1 - p) * x ^ 2 + Z ∧ _
        refine ⟨by nlinarith only [mz, mul_nonneg hp.le (sq_nonneg x)], ?_⟩; intro e; right; left
        have v : x=0 := by by_contra ne; nlinarith only [e, mz, mul_pos hp (sq_pos_of_ne_zero ne)]
        exact ⟨v, by rw [v] at e; dsimp [Z]; linarith only [e]⟩
      · change m≤U + p * (1 - x) ^ 2 ∧ _
        refine ⟨by nlinarith only [mu, mul_nonneg h0.le (sq_nonneg (1 - x))], ?_⟩
        intro e; right; right
        have v : x=1 := by
          by_contra ne; have z := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))
          nlinarith only [e, mu, mul_pos h0 z]
        exact ⟨v, by rw [v] at e; dsimp [U]; linarith only [e]⟩
      · have g := mul_pos hp pa.1; dsimp [Z] at mz
        exact ⟨by linarith only [g, mz], fun e => False.elim (by linarith only [g, mz, e])⟩
    intro x; constructor
    · rintro ⟨_, h⟩; apply (test x).2; apply le_antisymm _ (test x).1
      apply le_min ((h p ⟨h0.le, h1.le⟩).trans truthful); apply le_min
      · rw [← at0]; exact h _ ⟨le_rfl, by norm_num⟩
      · rw [← at1]; exact h _ ⟨by norm_num, le_rfl⟩
    · rintro (⟨rfl, e⟩|⟨rfl, e⟩|⟨rfl, e⟩)
      · exact ⟨⟨h0.le, h1.le⟩, fun q _ => truthful.trans (e ▸ (test q).1)⟩
      · exact ⟨⟨le_rfl, by norm_num⟩, fun q _ => by rw [at0, e]; exact (test q).1⟩
      · exact ⟨⟨by norm_num, le_rfl⟩, fun q _ => by rw [at1, e]; exact (test q).1⟩
  refine ⟨solve, ?_⟩; intro l h lp lh hu
  have point p (ip : p ∈ J) : best p p ↔ p≤a ∧ 1 - p≤b := by
    rw [solve _ ip]; have pp := ip.1; have hp := sub_pos.mpr ip.2
    have L : p * (1 - p)≤p * b ↔ 1 - p≤b := mul_le_mul_iff_right₀ pp
    have U : p * (1 - p)≤(1 - p) * a ↔ p≤a := by rw [mul_comm p]; exact mul_le_mul_iff_right₀ hp
    grind [ip.2]
  constructor
  · intro all; exact ⟨((point h ⟨lp.trans_le lh, hu⟩).1 (all h ⟨lh, le_rfl⟩)).1,
      ((point l ⟨lp, lh.trans_lt hu⟩).1 (all l ⟨le_rfl, lh⟩)).2⟩
  · rintro ⟨x, y⟩ p ⟨pl, ph⟩; exact (point p ⟨lp.trans_le pl, ph.trans_lt hu⟩).2
      ⟨ph.trans x, by linarith⟩

end MathlibExt.GameTheory.ForecastRetraction
