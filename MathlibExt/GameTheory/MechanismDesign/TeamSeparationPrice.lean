/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Personal success pay when the common interaction rate is bounded -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TeamSeparationPrice

/-- **A worker's expected variable pay less private effort cost.** Two workers
choose their own probabilities of success in $[0,1]$. Given efforts the outcomes are
independent. A worker earns its personal base bonus $a$ for its own success, and the
common adjustment $b$ if both succeed; it spends half its own squared effort. Rates
are real and an interaction adjustment may be negative. The other worker keeps its
own base rate but uses the same adjustment. Fixed wages are omitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The base bonuses and common interaction payment are specified here. -/
def payoff (a b x y : ℝ) := a * x + b * x * y - x ^ 2 / 2

/-- **Separating two interior effort targets has a sharp personal-bonus price.**
Fix two unequal targets $0<l<h<1$ and a cap $0≤r<1$ on the absolute interaction
rate. At any rates achieving the ordered targets in pure equilibrium, the two base
bonuses differ by at least $(1-r)(h-l)$. Equality fixes all three rates. At these
minimizing rates the targets are the unique pure equilibrium, including boundary
deviations. In contrast, allowing interaction rate minus one and equal personal
bonuses $h+l$ makes every feasible pair totaling $h+l$ an equilibrium, and no other
pair is one. Anonymous base pay there implements the targets but cannot select them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the best-reply
criterion. The separation cost and the anonymous boundary are derived here. -/
theorem price (l h r : ℝ) (targets : 0 < l ∧ l < h ∧ h < 1) (cap : r ∈ Set.Ico 0 1) :
    let best := fun a b x y : ℝ => x ∈ Set.Icc 0 1 ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, payoff a b z y≤payoff a b x y
    let eq := fun a d b x y => best a b x y ∧ best d b y x
    let A := h + r * l; let D := l + r * h
    (∀ a d b : ℝ,|b|≤r → eq a d b h l → (1 - r) * (h - l)≤|a - d| ∧
      (|a - d|=(1 - r) * (h - l) ↔ a=A ∧ d=D ∧ b= -r)) ∧
      (∀ x y, eq A D (-r) x y ↔ x=h ∧ y=l) ∧
      ∀ x y, eq (h + l) (h + l) (-1) x y ↔
        x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ x + y=h + l := by
  intro best eq A D; let clip := fun t : ℝ => max 0 (min 1 t)
  have opt a b x y : best a b x y ↔ x=clip (a + b * y) := by
    let t := a + b * y; let q := clip t
    have box : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    have gain z (inside : z ∈ Set.Icc (0 : ℝ) 1) :
        (z - q) ^ 2 / 2≤payoff a b q y - payoff a b z y := by
      have sign : 0≤(q - t) * (z - q) := by
        dsimp [q, clip]; rcases le_or_gt t 0 with low|pos
        · rw [min_eq_right (low.trans zero_le_one), max_eq_left low]; simp only [zero_sub, sub_zero]
          exact mul_nonneg (by linarith) inside.1
        · rcases le_or_gt t 1 with mid|high
          · rw [min_eq_right mid, max_eq_right pos.le, sub_self, zero_mul]
          · rw [min_eq_left high.le, max_eq_right zero_le_one]
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr high.le) (sub_nonpos.mpr inside.2)
      dsimp [payoff, t] at sign ⊢; nlinarith only [sign]
    constructor
    · rintro ⟨boxX, win⟩; change x=q; by_contra ne
      nlinarith only [win q box, gain x boxX, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · intro e; change x=q at e; subst x
      exact ⟨box, fun z hz => by nlinarith only [gain z hz, sq_nonneg (z - q)]⟩
  have pin t z (inZ : z ∈ Set.Ioo (0 : ℝ) 1) (e : z=clip t) : t=z := by
    dsimp [clip] at e; rcases le_total t 1 with lt|gt <;>
      first | rw [min_eq_right lt] at e | rw [min_eq_left gt] at e
    · rcases le_total t 0 with a|b
      · rw [max_eq_left a] at e; linarith [inZ.1]
      · rw [max_eq_right b] at e; exact e.symm
    · rw [max_eq_right zero_le_one] at e; linarith only [e, inZ.2]
  have fixed t (lo : 0≤t) (hi : t≤1) : clip t=t := by
    dsimp [clip]; rw [min_eq_right hi, max_eq_right lo]
  have hd := targets.1.trans targets.2.1; have lr := targets.2.1.trans targets.2.2
  have anch : clip (A+-r * l)=h ∧ clip (D+-r * h)=l := by
    dsimp [A, D]; ring_nf; exact ⟨fixed h hd.le targets.2.2.le, fixed l targets.1.le lr.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a d b lim wins; have u := pin _ h ⟨hd, targets.2.2⟩ ((opt ..).1 wins.1)
    have v := pin _ l ⟨targets.1, lr⟩ ((opt ..).1 wins.2); have low := (abs_le.mp lim).1
    have gap : a - d=(1 + b) * (h - l) := by linarith only [u, v]
    have nn : 0<1 + b := by linarith only [cap.2, low]
    rw [abs_of_pos (gap.symm ▸ mul_pos nn (sub_pos.mpr targets.2.1)), gap]
    have le := mul_le_mul_of_nonneg_right (show 1 - r≤1 + b by linarith)
      (sub_nonneg.mpr targets.2.1.le)
    refine ⟨le, ?_, ?_⟩
    · intro e; have z := mul_right_cancel₀ (sub_ne_zero.mpr targets.2.1.ne') e
      have br : b= -r := by linarith only [z]
      rw [br] at u v; dsimp [A, D]; exact ⟨by linarith, by linarith, br⟩
    · rintro ⟨_, _, rfl⟩; ring
  · intro x y; dsimp [eq]; rw [opt, opt]; constructor
    · rintro ⟨ex, ey⟩
      have lip u v : |clip u - clip v|≤|u - v| := by
        dsimp [clip]; rw [abs_le]; rcases le_total 0 (u - v) with p|p <;>
          first | rw [abs_of_nonneg p] | rw [abs_of_nonpos p]
        all_goals simp only [max_def, min_def]; split_ifs <;> constructor <;> linarith
      have ux := lip (A+-r * y) (A+-r * l); have uy := lip (D+-r * x) (D+-r * h)
      rw [← ex, anch.1] at ux; rw [← ey, anch.2] at uy
      have prod a u v : |a+-r * u - (a+-r * v)|=r*|u - v| := by
        rw [show a+-r * u - (a+-r * v)= -r * (u - v) by ring, abs_mul, abs_neg, abs_of_nonneg cap.1]
      rw [prod] at ux uy; by_cases ne : x=h
      · rw [ne, sub_self, abs_zero, mul_zero] at uy
        exact ⟨ne, sub_eq_zero.mp (abs_nonpos_iff.mp uy)⟩
      · exfalso; have gain := mul_le_mul_of_nonneg_left uy cap.1
        have loss := mul_pos (sub_pos.mpr cap.2) (abs_pos.mpr (sub_ne_zero.mpr ne))
        have again := mul_nonneg cap.1 loss.le; nlinarith only [gain, ux, loss, again]
    · rintro ⟨rfl, rfl⟩; exact ⟨anch.1.symm, anch.2.symm⟩
  · intro x y; constructor
    · rintro ⟨a, d⟩; refine ⟨a.1, d.1, ?_⟩; have ex := (opt ..).1 a; have ey := (opt ..).1 d
      dsimp [clip] at ex ey; simp only [max_def, min_def] at ex ey
      split_ifs at ex ey <;> linarith [a.1.1, a.1.2, d.1.1, d.1.2, hd, targets.1, targets.2.2, lr]
    · rintro ⟨hx, hy, sum⟩; dsimp [eq]; rw [opt, opt]
      rw [show h + l+ -1 * y=x by linarith, show h + l+ -1 * x=y by linarith,
        fixed x hx.1 hx.2, fixed y hy.1 hy.2]
      exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.TeamSeparationPrice
