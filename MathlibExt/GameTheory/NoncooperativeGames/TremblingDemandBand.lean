/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Uniform demand mistakes restrict intended bargaining splits -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TremblingDemandBand

/-- **Expected payoff from an intended claim against a fallible rival demand.** Claims
range over the unit interval. A compatible pair receives its demands; both get zero if
the sum exceeds one. With probability $p$ the rival's intended demand is replaced by
a uniform draw, so a claim $x$ then succeeds with probability $1-x$. A player's own
independent replacement contributes a term independent of its intended choice, and
this function gives its return conditional on executing the intended claim.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, p. 210, discusses dividing
trade gains. The simultaneous demand rule and the uniform mistakes are defined here. -/
def net (p x y : ℝ) := (if x + y≤1 then (1 - p) * x else 0) + p * x * (1 - x)

/-- **Every equilibrium clears the pie, but the extreme viable split changes regime.**
For positive mistake probability below one, an intended equilibrium divides exactly
one unit. Each claim $z$ must satisfy $2pz≤1$ and $z(1-pz)≥p/4$; these tests are also
sufficient. The first precludes a smaller, still-compatible claim with better insurance
against the rival's mistake. The second precludes a claim seeking only the mistaken
rival. The upper endpoint $1/(2p)$ is actually claimed in equilibrium exactly when
$p≥3/5$. Thus just imposing the first restriction misses the low-error regime.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, p. 210, describes bargaining
opportunities. The robustness of demand splits under errors is proved here. -/
theorem splits (p : ℝ) (error : p ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1
    let best := fun x y => x ∈ I ∧ ∀ z ∈ I, net p z y≤net p x y
    let ok := fun z : ℝ => 2 * p * z≤1 ∧ p / 4≤z * (1 - p * z)
    (∀ x y, (best x y ∧ best y x) ↔ x ∈ I ∧ y ∈ I ∧ x + y=1 ∧ ok x ∧ ok y) ∧
      ((∃ y, best (1 / (2 * p)) y ∧ best y (1 / (2 * p))) ↔ 3 / 5≤p) := by
  intro I best ok
  have pp := error.1; have lt := error.2
  let f := fun z : ℝ => z * (1 - p * z)
  have full x y (h : x + y≤1) : net p x y=f x := by dsimp [net, f]; rw [ite_eq_left h]; ring
  have fail x y (h : 1<x + y) : net p x y=p * x * (1 - x) := by simp [net, h.not_ge]
  have guard x y (b : best x y) : p / 4≤net p x y := by
    apply le_trans _ (b.2 (1 / 2) (by constructor <;> norm_num))
    dsimp [net]; split_ifs <;> linarith only [lt]
  have gain x y (b : best x y) (gap : x + y<1) (low : x<1 / 2) : False := by
    let z := min (1 / 2) (1 - y); have raise : x<z := lt_min low (by linarith)
    have h := b.2 z ⟨b.1.1.trans raise.le, (min_le_left ..).trans (by norm_num)⟩
    rw [full _ _ (by linarith only [min_le_right (1 / 2 : ℝ) (1 - y)]), full _ _ gap.le] at h
    have small : x + z<1 := by linarith only [low, min_le_left (1 / 2 : ℝ) (1 - y)]
    have mon := mul_lt_mul_of_pos_left small pp; dsimp [f] at h
    nlinarith only [h, mul_pos (sub_pos.mpr raise)
      (show 0<1 - p * (x + z) by linarith only [mon, lt])]
  have clear x y (a : best x y) (b : best y x) : x + y=1 := by
    rcases lt_trichotomy (x + y) 1 with l|eq|l
    · by_cases sm : x<1 / 2
      · exact (gain _ _ a l sm).elim
      · exact (gain _ _ b (by linarith) (by linarith)).elim
    · exact eq
    · have half u v (z : best u v) (lv : 1<u + v) : u=1 / 2 := by
        have g := guard _ _ z; rw [fail _ _ lv] at g; by_contra ne
        nlinarith only [g, mul_pos pp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      linarith only [half _ _ a l, half _ _ b (by linarith), l]
  let U := 1 / (2 * p); have den : 0<2 * p := by positivity
  have id : U * (2 * p)=1 := one_div_mul_cancel den.ne'
  have one x y (ix : x ∈ I) (sum : x + y=1) : best x y ↔ ok x := by
    constructor
    · intro b; refine ⟨?_, ?_⟩
      · by_contra! hi; have below : U<x := (div_lt_iff₀ den).2 (by linarith)
        have v := b.2 U ⟨(one_div_pos.mpr den).le, below.le.trans ix.2⟩
        rw [full _ _ (by linarith), full _ _ sum.le] at v; dsimp [f] at v
        nlinarith only [v, mul_pos pp (sq_pos_of_ne_zero (sub_ne_zero.mpr below.ne)),
          congrArg (·*(x - U)) id]
      · have g := guard _ _ b; rwa [full _ _ sum.le] at g
    · rintro ⟨top, bot⟩; refine ⟨ix, ?_⟩; intro z _; rw [full _ _ sum.le]
      rcases le_or_gt (z + y) 1 with yes|no
      · rw [full _ _ yes]; have zx : z≤x := by linarith
        have q := mul_le_mul_of_nonneg_left zx pp.le; dsimp [f]
        nlinarith only [mul_nonneg (sub_nonneg.mpr zx)
          (show 0≤1 - p * (x + z) by linarith only [top, q])]
      · rw [fail _ _ no]; dsimp [f]; nlinarith only [bot, mul_nonneg pp.le (sq_nonneg (z - 1 / 2))]
  have rule x y : (best x y ∧ best y x) ↔ x ∈ I ∧ y ∈ I ∧ x + y=1 ∧ ok x ∧ ok y := by
    constructor
    · rintro ⟨a, b⟩; have sum := clear _ _ a b
      exact ⟨a.1, b.1, sum, (one _ _ a.1 sum).1 a, (one _ _ b.1 (by linarith)).1 b⟩
    · rintro ⟨a, b, sum, h, j⟩; exact ⟨(one _ _ a sum).2 h, (one _ _ b (by linarith)).2 j⟩
  refine ⟨rule, ?_⟩
  have key : p / 4≤f (1 - U) ↔ 3 / 5≤p := by
    have calc' : (f (1 - U) - p / 4) * (4 * p)=(1 - p) * (5 * p - 3) := by
      dsimp [f, U]; field_simp; ring
    have pr : 0<4 * p := by positivity
    constructor
    · intro le; have h := mul_nonneg (sub_nonneg.mpr le) pr.le; rw [calc'] at h
      have t := nonneg_of_mul_nonneg_right h (sub_pos.mpr lt); linarith only [t]
    · intro le; apply le_of_sub_nonneg; apply nonneg_of_mul_nonneg_left (b := 4 * p) _ pr
      rw [calc']; exact mul_nonneg (sub_nonneg.mpr lt.le) (by linarith)
  constructor
  · rintro ⟨y, h⟩; obtain ⟨_, _, sum, _, oy⟩ := (rule U y).1 h
    exact key.1 (by rw [show 1 - U=y by linarith only [sum]]; exact oy.2)
  · intro le; refine ⟨1 - U, (rule U (1 - U)).2 ?_⟩
    have up : 0<U := one_div_pos.mpr den
    have bound : U≤1 := (div_le_one den).2 (by linarith)
    have mid : 1 / 2<U := (lt_div_iff₀ den).2 (by linarith)
    have bestU : f (1 - U)≤f U := by
      dsimp [f]; nlinarith only [mul_nonneg pp.le (sq_nonneg (1 - 2 * U)),
        congrArg (·*(1 - 2 * U)) id]
    exact ⟨⟨up.le, bound⟩,⟨by linarith, by linarith⟩, by ring,⟨by linarith only [id],
      (key.2 le).trans bestU⟩,⟨by nlinarith only [id, lt, pp], key.2 le⟩⟩

end MathlibExt.GameTheory.TremblingDemandBand
