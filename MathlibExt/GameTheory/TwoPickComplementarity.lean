/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # How dependence changes a two-pick team payoff -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoPickComplementarity

open Finset

/-- **Weighted team score for two named picks.** Each background state $i$ has weight $w_i$.
The two picks have marginal probabilities $p,q$ and joint inclusion probability $z$, the same
in each state. Apply the terminal score $f_i$ to the four possible inclusion patterns, weight
them, and sum with the background weights. These pattern weights describe a law for
$p,q∈[0,1]$ and $\max(0,p+q-1)≤z≤\min(p,q)$; the score is an expected score when, in
addition, the background weights are nonnegative and sum to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1 and its biased-coin extension,
p. 173, use independent random subsets. The fixed-marginal family of team laws is defined here. -/
def mean {I : Type*} [Fintype I] (w : I → ℝ) (f : I → Bool → Bool → ℝ) (p q z : ℝ) :=
  ∑ i, w i * ((1 - p - q + z) * f i false false + (p - z) * f i true false+
    (q - z) * f i false true + z * f i true true)

/-- **Correlation correction and exact extremes.** Let $p,q∈[0,1]$ be the named players'
inclusion probabilities and $D$ the background-weighted payoff for both plus neither minus
the two singleton payoffs. Relative to independent inclusion, the score change is $(z-pq)D$.
Among the laws of this family, in which the joint inclusion probability $z$ is the same in
every background state and lies in $[\max(0,p+q-1),\min(p,q)]$, the least and greatest scores
are the smaller and the larger of the scores at the two endpoints; within this family the
score does not depend on $z$ when $D=0$. The formulas hold for arbitrary real background
weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1, p. 173, gives an expectation under
independent inclusion. These sharp bounds for this family of terminal laws are proved here;
they do not assert a game value for a correlated sequence of turns. -/
theorem extremes {I : Type*} [Fintype I] (w : I → ℝ) (f : I → Bool → Bool → ℝ) (p q : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let D := ∑ i, w i * (f i true true + f i false false - f i true false - f i false true)
    let l := max 0 (p + q - 1); let h := min p q; let score := mean w f p q
    (∀ z, score z - score (p * q) = (z - p * q) * D) ∧
    (∀ z, z ∈ Set.Icc l h ↔ 0 ≤ z ∧ 0 ≤ p - z ∧ 0 ≤ q - z ∧ 0 ≤ 1 - p - q + z) ∧
    IsLeast (score '' Set.Icc l h) (min (score l) (score h)) ∧
    IsGreatest (score '' Set.Icc l h) (max (score l) (score h)) := by
  intro D l h score
  have linear (z t : ℝ) : score z - score t = (z - t) * D := by
    dsimp [score, mean, D]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _; ring
  have lh : l ≤ h := max_le (le_min hp.1 hq.1) (le_min (by linarith [hq.2]) (by linarith [hp.2]))
  have e : ∀ z, z ∈ Set.Icc l h ↔ 0 ≤ z ∧ 0 ≤ p - z ∧ 0 ≤ q - z ∧ 0 ≤ 1 - p - q + z := by
    intro z; change (max 0 (p + q - 1) ≤ z ∧ z ≤ min p q) ↔ _
    rw [max_le_iff, le_min_iff]; constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, by linarith⟩, by linarith, by linarith⟩
  refine ⟨fun z => linear z _, e, ?_⟩
  have left : score l ∈ score '' Set.Icc l h := ⟨l,⟨le_rfl, lh⟩, rfl⟩
  have right : score h ∈ score '' Set.Icc l h := ⟨h,⟨lh, le_rfl⟩, rfl⟩
  have mono (z t : ℝ) (zt : z ≤ t) (pos : 0 ≤ D) : score z ≤ score t := by
    linarith [linear t z, mul_nonneg (sub_nonneg.mpr zt) pos]
  have anti (z t : ℝ) (zt : z ≤ t) (neg : D ≤ 0) : score t ≤ score z := by
    linarith [linear t z, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr zt) neg]
  rcases le_total 0 D with pos|neg
  · rw [min_eq_left (mono l h lh pos), max_eq_right (mono l h lh pos)]
    exact ⟨⟨left, fun _ ⟨z, hz, e⟩ => e ▸ mono l z hz.1 pos⟩,
      ⟨right, fun _ ⟨z, hz, e⟩ => e ▸ mono z h hz.2 pos⟩⟩
  · rw [min_eq_right (anti l h lh neg), max_eq_left (anti l h lh neg)]
    exact ⟨⟨right, fun _ ⟨z, hz, e⟩ => e ▸ anti z h hz.2 neg⟩,
      ⟨left, fun _ ⟨z, hz, e⟩ => e ▸ anti l z hz.1 neg⟩⟩

/-- **Two independent changes in selection probability.** Raise the first pick's probability
from $p$ to $P$ and the second's from $q$ to $Q$, independently over a finite weighted
background. The joint change in the weighted terminal score minus the two separate changes
is $(P-p)(Q-q)$ times the background-weighted four-corner payoff difference. In particular
complementarity for all increasing probability pairs holds exactly when that weighted
difference is nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1 and the subsequent biased-coin
discussion, p. 173, concern independent subsets. The interaction identity is proved here. -/
theorem mixed_change {I : Type*} [Fintype I] (w : I → ℝ) (f : I → Bool → Bool → ℝ) :
    let V := fun p q => mean w f p q (p * q)
    let d := ∑ i, w i * (f i true true + f i false false - f i true false - f i false true)
    (∀ p P q Q, V P Q - V p Q - V P q + V p q = (P - p) * (Q - q) * d) ∧
    ((∀ p P q Q : ℝ, 0 ≤ p → p ≤ P → P ≤ 1 → 0 ≤ q → q ≤ Q → Q ≤ 1 →
      0 ≤ V P Q - V p Q - V P q + V p q) ↔ 0 ≤ d) := by
  intro V d; have eq (p P q Q : ℝ) : V P Q - V p Q - V P q + V p q = (P - p) * (Q - q) * d := by
    dsimp [V, mean, d]; rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _; ring
  refine ⟨eq,⟨?_, ?_⟩⟩
  · intro h
    have b := h 0 1 0 1 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    rw [eq] at b; simpa using b
  · intro hd p P q Q _ hp _ _ hq _; rw [eq]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp)
      (sub_nonneg.mpr hq)) hd

end MathlibExt.GameTheory.TwoPickComplementarity
