/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A single prize for two independent referral efforts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingleReferralCredit

/-- **A referrer's payoff when duplicate successes receive a single credit.** Effort is
the independent success probability $x$ between zero and one, costing $cx^2/2$. A sole
success receives prize $B$. When both succeed, the first referrer gets the prize with
probability $t$ and the second with probability $1-t$; the two never both receive it.
The second has the same payoff function with the players and the tie probability reversed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.2.2, p. 77, describes shared rewards
on coincident choices. The stochastic effort and single-credit payoff are defined here. -/
def pay (c B t x y : ℝ) := B * x * (1 - (1 - t) * y) - c * x ^ 2 / 2

/-- **An implementable pair of interior referral efforts pins down the contract.** For
positive costs $a,b$ and target efforts $0<u,v<1$, the only possible prize is
$B_0=(au^2+bv^2)/(u+v-uv)$ and the only possible first-referrer tie credit is
$t_0=(B_0-bv)/(B_0u)$. Implementation is possible exactly when $0≤t_0≤1$.
With that contract the target is the unique pure equilibrium even among deviations and
alternative equilibria at zero or full effort. A tie credit of zero or one is allowed.
The two efforts are chosen separately, not by one decision maker maximizing joint pay.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.2.2, p. 77, gives a reward-sharing
game. The prize inverse and equilibrium uniqueness are derived here. -/
theorem implement (a b u v : ℝ) (ac : 0 < a) (bc : 0 < b)
    (U : u ∈ Set.Ioo 0 1) (V : v ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1
    let eq := fun B t x y => x ∈ I ∧ y ∈ I ∧ (∀ z ∈ I, pay a B t z y ≤ pay a B t x y) ∧
      ∀ z ∈ I, pay b B (1 - t) z x ≤ pay b B (1 - t) y x
    let W := u + v - u * v; let P := (a * u ^ 2 + b * v ^ 2) / W; let T := (P - b * v) / (P * u)
    0 < P ∧ (∀ B > 0,∀ t ∈ I, eq B t u v ↔ B=P ∧ t=T) ∧
      ((∃ B > 0,∃ t ∈ I, eq B t u v) ↔ T ∈ I) ∧
      (T ∈ I → ∀ x y, eq P T x y ↔ x=u ∧ y=v) := by
  intro I eq W P T
  have wp : 0 < W := by dsimp [W]; nlinarith only [U.1, mul_pos V.1 (sub_pos.mpr U.2)]
  have pp : 0 < P :=
    div_pos (add_pos (mul_pos ac (sq_pos_of_pos U.1)) (mul_pos bc (sq_pos_of_pos V.1))) wp
  have pid := div_mul_cancel₀ (a * u ^ 2 + b * v ^ 2) wp.ne'; change P * W=_ at pid
  have tid := div_mul_cancel₀ (P - b * v) (mul_pos pp U.1).ne'; change T * (P * u)=_ at tid
  let br := fun c B t y : ℝ => min 1 (B * (1 - (1 - t) * y) / c)
  have best c (hc : 0 < c) B (pr : 0 < B) t (tt : t ∈ I) y (yy : y ∈ I) x (xx : x ∈ I) :
      (∀ z ∈ I, pay c B t z y ≤ pay c B t x y) ↔ x=br c B t y := by
    let s := B * (1 - (1 - t) * y) / c
    have id : s * c=B * (1 - (1 - t) * y) := div_mul_cancel₀ _ hc.ne'
    have nz : 0 ≤ s :=
      div_nonneg (mul_nonneg pr.le (by nlinarith only [mul_nonneg tt.1 yy.1, yy.2])) hc.le
    have legal : min 1 s ∈ I := ⟨le_min zero_le_one nz, min_le_left ..⟩
    have diff z q : pay c B t z y - pay c B t q y=c / 2 * (z - q) * (2 * s - z - q) := by
      dsimp [pay]; linear_combination (q - z) * id
    have peak z (hz : z ∈ I) : pay c B t z y ≤ pay c B t (min 1 s) y ∧
        (pay c B t z y=pay c B t (min 1 s) y → z=min 1 s) := by
      by_cases same : z=min 1 s
      · rw [same]; simp
      · rcases le_or_gt s 1 with h | h
        · rw [min_eq_right h] at same ⊢; have k := diff s z
          have pos := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm same)))
          have strict : pay c B t z y < pay c B t s y := by nlinarith only [k, pos]
          exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩
        · rw [min_eq_left h.le] at same ⊢; have k := diff 1 z
          have small := sub_pos.mpr (lt_of_le_of_ne hz.2 same)
          have p := mul_pos (mul_pos (by linarith : 0 < c / 2) small)
            (by linarith [hz.2] : 0 < 2 * s - 1 - z)
          have strict : pay c B t z y < pay c B t 1 y := by linarith only [k, p]
          exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩
    exact ⟨fun h => (peak x xx).2 (le_antisymm (peak x xx).1 (h _ legal)),
      fun e z hz => e ▸ (peak z hz).1⟩
  have euler B (pr : 0 < B) t (tt : t ∈ I) : eq B t u v ↔
      a * u=B * (1 - (1 - t) * v) ∧ b * v=B * (1 - t * u) := by
    have uu : u ∈ I := ⟨U.1.le, U.2.le⟩; have vv : v ∈ I := ⟨V.1.le, V.2.le⟩
    have tc : 1 - t ∈ I := ⟨by linarith [tt.2], by linarith [tt.1]⟩
    dsimp only [eq]; rw [best a ac B pr t tt v vv u uu, best b bc B pr (1 - t) tc u uu v vv]
    dsimp [br]; rw [show 1 - (1 - t)=t by ring]; constructor
    · rintro ⟨_, _, e, f⟩
      have get {x y : ℝ} (lt : x < 1) (eq : x=min 1 y) : x=y := by
        rcases le_total y 1 with l|l
        · simpa [min_eq_right l] using eq
        · rw [min_eq_left l] at eq; linarith
      have x := (eq_div_iff ac.ne').1 (get U.2 e); have y := (eq_div_iff bc.ne').1 (get V.2 f)
      exact ⟨by linarith only [x], by linarith only [y]⟩
    · rintro ⟨x, y⟩
      have e := (eq_div_iff ac.ne').2 (show u * a=B * (1 - (1 - t) * v) by linarith only [x])
      have f := (eq_div_iff bc.ne').2 (show v * b=B * (1 - t * u) by linarith only [y])
      rw [← e,← f, min_eq_right U.2.le, min_eq_right V.2.le]; exact ⟨uu, vv, rfl, rfl⟩
  have inv B (pr : 0 < B) t (tt : t ∈ I) : eq B t u v ↔ B=P ∧ t=T := by
    rw [euler B pr t tt]; constructor
    · rintro ⟨x, y⟩; have e : B=P := by
        apply mul_right_cancel₀ wp.ne'; dsimp [W] at pid ⊢
        linear_combination -u * x - v * y - pid
      subst B; refine ⟨rfl, ?_⟩; apply mul_right_cancel₀ (mul_pos pp U.1).ne'
      linarith only [y, tid]
    · rintro ⟨rfl, rfl⟩; dsimp [W] at pid; constructor
      · apply mul_right_cancel₀ U.1.ne'; linear_combination -pid - v * tid
      · linarith only [tid]
  refine ⟨pp, inv,⟨?_, fun t => ⟨P, pp, T, t, (inv _ pp _ t).2 ⟨rfl, rfl⟩⟩⟩, ?_⟩
  · rintro ⟨B, pr, t, tt, h⟩; exact (inv _ pr _ tt).1 h |>.2 ▸ tt
  · intro tt x y; have fit := (inv _ pp _ tt).2 ⟨rfl, rfl⟩
    have eqs := (euler _ pp _ tt).1 fit
    have tc : 1 - T ∈ I := ⟨by linarith [tt.2], by linarith [tt.1]⟩
    have clip (p q : ℝ) (qu : q ≤ 1) : |min 1 p - q| ≤ |p - q| := by
      rcases le_or_gt p 1 with le|le
      · rw [min_eq_right le]
      · rw [min_eq_left le.le, abs_of_nonneg (sub_nonneg.mpr qu), abs_of_nonneg (by linarith)]
        linarith
    have product : P ^ 2 * T * (1 - T) < a * b := by
      apply (mul_lt_mul_iff_left₀ (mul_pos U.1 V.1)).1
      have sum : 0 < 1 - T * u - (1 - T) * v := by
        have uv := max_lt U.2 V.2
        nlinarith only [uv, mul_nonneg tt.1 (sub_nonneg.mpr (le_max_left u v)),
          mul_nonneg (sub_nonneg.mpr tt.2) (sub_nonneg.mpr (le_max_right u v))]
      have both : (a * u) * (b * v)=(P * (1 - (1 - T) * v)) * (P * (1 - T * u)) := by
        rw [eqs.1, eqs.2]
      nlinarith only [mul_pos (sq_pos_of_pos pp) sum, both]
    constructor
    · rintro ⟨xx, yy, h, j⟩; have a1 := (best _ ac _ pp _ tt _ yy _ xx).1 h
      have b1 := (best _ bc _ pp _ tc _ xx _ yy).1 j
      have bound c (cc : 0 < c) t (tc : t ∈ I) f z q (q1 : q ≤ 1)
          (fix : c * q=P * (1 - (1 - t) * z)) :
          |br c P t f - q| * c ≤ P * (1 - t)*|f - z| := by
        have l := clip (P * (1 - (1 - t) * f) / c) q q1
        apply le_trans (mul_le_mul_of_nonneg_right l cc.le)
        have eq : (P * (1 - (1 - t) * f) / c - q) * c= -(P * (1 - t) * (f - z)) := by
          rw [sub_mul, div_mul_cancel₀ _ cc.ne']; linarith only [fix]
        have absEq := congrArg abs eq
        rw [abs_mul, abs_of_pos cc, abs_neg, abs_mul, abs_mul, abs_of_pos pp,
          abs_of_nonneg (sub_nonneg.mpr tc.2)] at absEq
        exact absEq.le
      have a2 := bound a ac T tt y v u U.2.le eqs.1
      have b2 := bound b bc (1 - T) tc x u v V.2.le (by
        rw [show 1 - (1 - T)=T by ring]; exact eqs.2)
      rw [← a1] at a2; rw [← b1, show 1 - (1 - T)=T by ring] at b2
      have same : x=u := by
        by_contra ne; have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
        nlinarith only [mul_lt_mul_of_pos_right product pos, mul_le_mul_of_nonneg_right a2 bc.le,
          mul_le_mul_of_nonneg_right b2 (mul_nonneg pp.le (sub_nonneg.mpr tt.2))]
      rw [same, sub_self, abs_zero, mul_zero] at b2
      exact ⟨same, sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith only [b2, abs_nonneg (y - v), bc]))⟩
    · rintro ⟨rfl, rfl⟩; exact fit

end MathlibExt.GameTheory.SingleReferralCredit
