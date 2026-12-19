/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Deterring duplication when forecasts are graded after selecting the better one -/

@[expose] public section
namespace MathlibExt.GameTheory.MultipleForecastCharges

/-- **Expected loss of listing two reports instead of one.** On a binary event with
probability $p$, after the outcome the evaluator uses whichever report has smaller
squared error. Thus for ordered reports $l≤u$ the lower is used on failure and the
upper on success. A fixed listing fee $F$ and a spread charge $s(u-l)$ are paid. The
one-report risk $p(1-p)+(l-p)^2$ is taken as given. Only on success does the second
report change that baseline, by $(1-u)^2-(1-l)^2$ before charges.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, describes a quadratic
scoring rule. Selective grading and the listing charges are defined here. -/
def loss (p s F l u : ℝ) :=
  p * (1 - p) + (l - p) ^ 2 + p * ((1 - u) ^ 2 - (1 - l) ^ 2) + s * (u - l) + F

/-- **Uniform protection against extra forecasts has a sharp fee and a unique boundary pair.**
For a positive spread charge $s<1/2$, every belief is protected from a strict gain
by listing a second report exactly when $F≥(1/2-s)^2$. At the boundary the only tied
listing is $(s,1-s)$ at belief $1/2$. Thus the second report appears a positive distance
from the first even when the fee falls only infinitesimally below the threshold. For
an interior belief the best pair has gap $g=\max(0,1-s/(2p(1-p)))$, with the lower
report $p(1-g)$. Both the gain and the pair are derived against all ordered reports.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns forecast
incentives. The baseline is the Bernoulli squared-error identity in the Brier loss
module. Selective two-report grading and its fee frontier are analyzed here. -/
theorem frontier (s F : ℝ) (spread : s ∈ Set.Ioo 0 (1 / 2)) :
    let I := Set.Icc (0 : ℝ) 1; let q := fun p : ℝ => p * (1 - p)
    let g := fun p => max 0 (1 - s / (2 * q p)); let lo := fun p => p * (1 - g p)
    let T := (1 / 2 - s) ^ 2
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, let a := lo p; let b := a + g p
      0≤a ∧ a≤b ∧ b≤1 ∧ (∀ l u, 0≤l → l≤u → u≤1 →
        loss p s F a b≤loss p s F l u ∧ (loss p s F a b=loss p s F l u ↔ l=a ∧ u=b))) ∧
      ((∀ p ∈ I,∀ l u, 0≤l → l≤u → u≤1 → q p≤loss p s F l u) ↔ T≤F) ∧
      (∀ p ∈ I,∀ l u, 0≤l → l≤u → u≤1 → (loss p s T l u=q p ↔ p=1 / 2 ∧ l=s ∧ u=1 - s)) := by
  intro I q g lo T
  let gain := fun p d : ℝ => q p * (2 * d - d ^ 2) - s * d
  have id p l u K : loss p s K l u - q p=K - gain p (u - l) + (l - p * (1 - (u - l))) ^ 2 := by
    dsimp [loss, q, gain]; ring
  have sharp p (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0≤g p ∧ g p≤1 ∧
      ∀ d≥0, gain p d≤gain p (g p) ∧ (gain p d=gain p (g p) ↔ d=g p) := by
    have qp : 0<q p := mul_pos hp.1 (sub_pos.mpr hp.2)
    have den : 0<2 * q p := by positivity
    have ratio := div_mul_cancel₀ s den.ne'
    have r := div_pos spread.1 den
    refine ⟨le_max_left .., max_le zero_le_one (by linarith only [r]), ?_⟩; intro d dp
    rcases le_or_gt (1 - s / (2 * q p)) 0 with l|l
    · dsimp [g]; rw [max_eq_left l]; dsimp [gain]; ring_nf
      have sign : 2 * q p≤s := by
        simpa using (le_div_iff₀ den).1 (show 1≤s / (2 * q p) by linarith only [l])
      by_cases z : d=0
      · simp [z]
      · have dpos := lt_of_le_of_ne dp (Ne.symm z)
        have e := mul_nonneg dp (sub_nonneg.mpr sign); have b := mul_pos qp (sq_pos_of_pos dpos)
        constructor
        · nlinarith only [e, b]
        · exact iff_of_false (by nlinarith only [e, b]) z
    · dsimp [g]; rw [max_eq_right l.le]; let a := 1 - s / (2 * q p)
      have eq : gain p a - gain p d=q p * (d - a) ^ 2 := by
        dsimp only [gain]
        have deriv : 2 * q p * (1 - a)=s := by dsimp [a]; linarith only [ratio]
        linear_combination (a - d) * deriv
      rcases eq_or_ne d a with z|z
      · rw [z]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
      · have strict : gain p d<gain p a := by
          nlinarith only [eq, mul_pos qp (sq_pos_of_ne_zero (sub_ne_zero.mpr z))]
        exact ⟨strict.le, iff_of_false strict.ne z⟩
  have universal p l u (hl : 0≤l) (ord : l≤u) (hu : u≤1) :
      q p≤loss p s T l u ∧ (loss p s T l u=q p ↔ p=1 / 2 ∧ l=s ∧ u=1 - s) := by
    let d := u - l; have dpos : 0≤d := sub_nonneg.mpr ord
    have d1 : d≤1 := by dsimp [d]; linarith
    have diff : loss p s T l u - q p=
        (l - p * (1 - d)) ^ 2 + (p - 1 / 2) ^ 2 * (d * (2 - d))+
          (d - (1 - 2 * s)) ^ 2 / 4 := by
      rw [id p]; dsimp [gain, T, q, d]; ring
    have factor := mul_nonneg dpos (show 0≤2 - d by linarith)
    have middle := mul_nonneg (sq_nonneg (p - 1 / 2)) factor
    have left := sq_nonneg (l - p * (1 - d)); have right := sq_nonneg (d - (1 - 2 * s))
    refine ⟨by nlinarith only [diff, middle, left, right], ?_⟩
    constructor
    · intro e; have de : d=1 - 2 * s := by
        by_contra ne; nlinarith only [diff, e, middle, left, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      have positive : 0<d := by linarith only [spread.2, de]
      have pe : p=1 / 2 := by
        by_contra ne; have m := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
            (mul_pos positive (show 0<2 - d by linarith))
        nlinarith only [diff, e, m, sq_nonneg (l - p * (1 - d)), sq_nonneg (d - (1 - 2 * s))]
      have le : l=p * (1 - d) := by
        by_contra ne
        nlinarith only [diff, e, middle, sq_pos_of_ne_zero (sub_ne_zero.mpr ne), right]
      refine ⟨pe, ?_, ?_⟩ <;> rw [pe, de] at le <;> dsimp [d] at de <;> linarith only [le, de]
    · rintro ⟨rfl, rfl, rfl⟩; dsimp [loss, T, q]; ring
  refine ⟨?_,⟨?_, ?_⟩, fun p _ l u hl ho hu => (universal p l u hl ho hu).2⟩
  · intro p hp a b; have info := sharp p hp; have bounds := info.2.1
    have ap : 0≤a := mul_nonneg hp.1.le (sub_nonneg.mpr bounds)
    have ab : a≤b := le_add_of_nonneg_right info.1
    have b1 : b≤1 := by
      dsimp [b, a, lo]; nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr bounds)]
    refine ⟨ap, ab, b1, ?_⟩; intro l u _ ord _; have base := id p a b F
    have hx := id p l u F
    have bg : b - a=g p := by dsimp [b]; ring
    rw [bg, show a=p * (1 - g p) from rfl, sub_self, zero_pow (by decide), add_zero] at base
    have v := info.2.2 (u - l) (sub_nonneg.mpr ord)
    refine ⟨by nlinarith only [base, hx, v.1, sq_nonneg (l - p * (1 - (u - l)))], ?_⟩
    constructor
    · intro e; have eg : gain p (u - l)=gain p (g p) := by
        apply le_antisymm v.1; nlinarith only [e, base, hx, sq_nonneg (l - p * (1 - (u - l)))]
      have gap := v.2.1 eg; have al : l=a := by
        by_contra ne; rw [gap, show p * (1 - g p)=a from rfl] at hx
        nlinarith only [hx, base, e, eg, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      exact ⟨al, by linarith only [al, gap, bg]⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro h; have e := h (1 / 2) (by constructor <;> norm_num) s (1 - s) spread.1.le
        (by linarith only [spread.2]) (by linarith only [spread.1])
    dsimp [loss, q] at e; dsimp [T]; linarith only [e]
  · intro enough p _ l u hl ord hu; have z := (universal p l u hl ord hu).1
    dsimp [loss] at z ⊢; linarith only [z, enough]

end MathlibExt.GameTheory.MultipleForecastCharges
