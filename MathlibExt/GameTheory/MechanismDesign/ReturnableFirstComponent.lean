/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A return option between two component auctions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReturnableFirstComponent

/-- **Payoff after winning the first component.** The two parts together are worth
one, neither alone has use, and the two rival prices are independent uniform draws
on the unit interval. A second bid $b$ wins at the rival price; otherwise a fraction
$r$ of the already paid first price $z$ is returned. The conditional payoff below
includes the sunk first payment as well as this contingent reimbursement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2 and Theorem 14.2.3,
p. 237, state the payment rule and unrestricted bidding benchmark. The return option is local. -/
def after (r z b : ℝ) := -z + b - b ^ 2 / 2 + (1 - b) * r * z

/-- **Partial reimbursement can minimize the probability of assembling both parts.**
Allow bids and reimbursement fractions throughout the unit interval. Write the
refund rate as $r=2u/(1+u²)$, $0≤u≤1$; this represents each rate exactly once.
After paying $z$ the unique best second bid is $1-rz$. Bidding first with optimal
continuation gives expected profit $x/2-x²/2+r²x³/6$ at opening bid $x$ and the
unique best opening is $(1+u²)/2$. Actual completion then has probability
$(1+u²)(2-u)/4$. It is one half at both extremes, strictly lower throughout the
interior, and reaches its unique minimum $25/54$ at refund rate $3/5$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2 and Theorem 14.2.3,
p. 237, concern an unrestricted single item. The sequential purchase conclusions are proved here. -/
theorem completion :
    let I := Set.Icc (0 : ℝ) 1; let R := fun u : ℝ => 2 * u / (1 + u ^ 2)
    let T := fun u : ℝ => (1 + u ^ 2) / 2
    let profit := fun r x : ℝ => x / 2 - x ^ 2 / 2 + r ^ 2 * x ^ 3 / 6
    let done := fun u => T u - R u * (T u) ^ 2 / 2
    StrictMonoOn R I ∧ (∀ r ∈ I,∃ u ∈ I, R u=r) ∧
      (∀ u ∈ I, let r := R u; let t := T u
        (∀ z ∈ I, 1 - r * z ∈ I ∧ ∀ b ∈ I, after r z b≤after r z (1 - r * z) ∧
          (after r z b=after r z (1 - r * z) ↔ b=1 - r * z)) ∧ t ∈ I ∧
          (∀ x ∈ I, profit r x≤profit r t ∧ (profit r x=profit r t ↔ x=t)) ∧
            done u=(1 + u ^ 2) * (2 - u) / 4 ∧ 25 / 54≤done u ∧ (done u=25 / 54 ↔ R u=3 / 5) ∧
              done u≤1 / 2 ∧ (done u=1 / 2 ↔ u=0 ∨ u=1)) := by
  intro I R T profit done
  have den u : (0 : ℝ)<1 + u ^ 2 := by positivity
  have mono : StrictMonoOn R I := by
    intro x hx y hy xy; apply (div_lt_div_iff₀ (den x) (den y)).2
    have small : x * y<1 := lt_of_le_of_lt (mul_le_of_le_one_right hx.1 hy.2) (xy.trans_le hy.2)
    nlinarith only [mul_pos (sub_pos.mpr xy) (sub_pos.mpr small)]
  have start : R 0=0 := by norm_num [R]
  have stop : R 1=1 := by norm_num [R]
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩; have one : (1 : ℝ) ∈ I := ⟨by norm_num, le_rfl⟩
  refine ⟨mono, ?_, ?_⟩
  · intro r hr; apply intermediate_value_Icc (show (0 : ℝ)≤1 by norm_num) (f := R)
    · dsimp [R]; fun_prop (disch := intro x _; exact (den x).ne')
    · rwa [start, stop]
  · intro u hu r t; have rn : 0≤r := start ▸ mono.monotoneOn zero hu hu.1
    have ru : r≤1 := stop ▸ mono.monotoneOn hu one hu.2
    have rt : r * t=u := by dsimp [r, t, T, R]; field_simp
    have tl : 0<t := by dsimp [t, T]; positivity
    have tu : t≤1 := by dsimp [t, T]; nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hu.2), hu.2]
    have root : 1 - 2 * t + r ^ 2 * t ^ 2=0 := by
      have h := congrArg (fun a : ℝ => a ^ 2) rt
      dsimp [t, T] at h ⊢; nlinarith only [h]
    refine ⟨?_,⟨tl.le, tu⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; have l := mul_nonneg rn hz.1; have h := (mul_le_of_le_one_left hz.1 ru).trans hz.2
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩; intro b _
      have gap : after r z (1 - r * z) - after r z b=(b - (1 - r * z)) ^ 2 / 2 := by
        dsimp [after]; ring
      refine ⟨by nlinarith only [gap, sq_nonneg (b - (1 - r * z))], ?_, ?_⟩
      · intro e; by_contra ne; nlinarith only [gap, e, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro rfl; rfl
    · intro x hx
      have gap : profit r t - profit r x=(x - t) ^ 2 * (3 - r ^ 2 * (x + 2 * t)) / 6 := by
        dsimp [profit]; nlinarith only [congrArg (x*·) root, congrArg (t*·) root]
      by_cases eq : x=t
      · subst x; simp
      · have small : x + 2 * t<3 := by by_contra! no; apply eq; linarith [hx.2]
        have coef : 0<3 - r ^ 2 * (x + 2 * t) := by
          have rr : r ^ 2≤1 := by nlinarith only [mul_nonneg rn (sub_nonneg.mpr ru), ru]
          nlinarith only [small, mul_nonneg (sub_nonneg.mpr rr)
            (show 0≤x + 2 * t by linarith [hx.1])]
        have h : profit r x<profit r t := by
          nlinarith only [gap, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr eq)) coef]
        exact ⟨h.le, iff_of_false h.ne eq⟩
    all_goals have form : done u=(1 + u ^ 2) * (2 - u) / 4 := by
                dsimp [done, R, T]; field_simp; ring
    · exact form
    all_goals rw [form]
    all_goals have low : (1 + u ^ 2) * (2 - u) / 4 - 25 / 54=
                (u - 1 / 3) ^ 2 * (1 / 3 - u / 4) := by ring
    all_goals have cf : 0<1 / 3 - u / 4 := by linarith [hu.2]
    · nlinarith only [low, mul_nonneg (sq_nonneg (u - 1 / 3)) cf.le]
    · have v : R (1 / 3)=3 / 5 := by norm_num [R]
      rw [← v, mono.eq_iff_eq hu (show (1 / 3 : ℝ) ∈ I by constructor <;> norm_num)]
      constructor
      · intro e; by_contra ne
        nlinarith only [e, low, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) cf]
      · rintro rfl; norm_num
    · nlinarith only [mul_nonneg hu.1 (sq_nonneg (1 - u))]
    · constructor
      · intro e; by_contra! ne
        nlinarith only [e, mul_pos (lt_of_le_of_ne hu.1 (Ne.symm ne.1)) (sq_pos_of_ne_zero
          (sub_ne_zero.mpr (Ne.symm ne.2)))]
      · rintro (rfl|rfl) <;> norm_num

end MathlibExt.GameTheory.ReturnableFirstComponent
