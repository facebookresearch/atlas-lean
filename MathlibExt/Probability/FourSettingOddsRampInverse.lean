/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibration of a geometric odds intervention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, estimating binary averages by independent sampling, pp. 24–25. Vadhan samples to estimate
finite averages. The binary odds intervention, noisy levels and four-reading identification are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourSettingOddsRampInverse

/-- **Reported success rate at one setting of an odds intervention.** With low
and high reporter levels $a,b$, the latent positive odds are $x$ at baseline and are
multiplied by $s$ at each step. The reported mean is affine in the latent success probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, estimating binary averages by independent sampling, pp. 24–25. Vadhan treats averages of
finite binary observations. This noisy geometric-odds readout is defined here. -/
noncomputable def rate (a b x s : ℝ) (j : ℕ) := (a+b*(x*s^j))/(1+x*s^j)

/-- **Four equally spaced settings separate the odds step from reporter noise.**
Assume positive baseline odds, an increasing odds multiplier strictly above one, and two
different reporter levels. The rise in the reporter need not be positive. An observable
cross ratio identifies the multiplier up to reciprocal, hence uniquely on this range. A
second ratio pins the baseline odds, and the first two levels then identify the reporter.
If the levels coincide, every odds profile instead gives the same constant report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, estimating binary averages by independent sampling, pp. 24–25. Vadhan estimates finite
averages. The four-setting calibration and the flat-reporter obstruction are proved here. -/
theorem identify (a b x s : ℝ) (non : a ≠ b) (px : 0 < x) (step : 1 < s) :
    let Y := rate a b x s
    let cr := fun (f : ℕ → ℝ) ↦ ((f 2-f 0)*(f 3-f 1))/((f 1-f 0)*(f 3-f 2))
    let rr := fun (f : ℕ → ℝ) ↦ (f 2-f 1)/(f 1-f 0)
    cr Y=(s+1)^2/s ∧ rr Y=s*(1+x)/(1+x*s^2) ∧
      (∀ c d u t : ℝ,0 < u → 1 < t → (∀ j,j < 4 → Y j=rate c d u t j) →
        a=c ∧ b=d ∧ x=u ∧ s=t) ∧ ∀ c u t : ℝ,0 < u → 0 < t → ∀ j,rate c c u t j=c := by
  intro Y cr rr
  have form (a b x s : ℝ) (ab : a≠b) (p : 0 < x) (q : 1 < s) :
      cr (rate a b x s)=(s+1)^2/s ∧ rr (rate a b x s)=s*(1+x)/(1+x*s^2) := by
    let F := rate a b x s
    have d (i j : ℕ) : F j-F i=(b-a)*x*(s^j-s^i)/((1+x*s^j)*(1+x*s^i)) := by
      have ps : 0 < s := lt_trans zero_lt_one q; dsimp [F,rate]; field_simp; ring
    have ps : 0 < s := lt_trans zero_lt_one q
    have z1 : s-1≠0 := sub_ne_zero.mpr q.ne'
    have z2 : s^3-s^2≠0 := by have h := mul_pos (sq_pos_of_pos ps) (sub_pos.mpr q); nlinarith
    have z3 : b-a ≠ 0 := sub_ne_zero.mpr ab.symm
    constructor
    · change ((F 2-F 0)*(F 3-F 1))/((F 1-F 0)*(F 3-F 2))=_
      rw [d 0 2,d 1 3,d 0 1,d 2 3,pow_zero,pow_one]; field_simp [z1,z2,z3]; ring
    · change (F 2-F 1)/(F 1-F 0)=_; rw [d 1 2,d 0 1,pow_zero,pow_one]; field_simp [z1,z3]
  have fixed := form a b x s non px step
  refine ⟨fixed.1,fixed.2,?_,?_⟩
  · intro c d u t pu pt all
    have flat c z k (pz : 0 < z) (pk : 0 < k) j : rate c c z k j=c := by
      dsimp [rate]; field_simp
    have cd : c≠d := by
      rintro rfl; have zero := all 0 (by decide); have one := all 1 (by decide)
      rw [flat c u t pu (zero_lt_one.trans pt)] at zero one
      dsimp [Y,rate] at zero one; field_simp at zero one
      have e : x*(s-1)*(b-c)=0 := by linear_combination one-zero
      rcases mul_eq_zero.mp e with e|e
      · exact (mul_ne_zero px.ne' (sub_ne_zero.mpr step.ne') e).elim
      · apply non; linear_combination zero-(x+1)*e
    have other := form c d u t cd pu pt
    have cross := fixed.1.symm; change _=cr Y at cross
    dsimp only [cr] at cross
    rw [all 2 (by decide),all 0 (by decide),all 3 (by decide),all 1 (by decide)] at cross
    have e := cross.trans other.1
    rw [div_eq_div_iff (zero_lt_one.trans step).ne' (zero_lt_one.trans pt).ne'] at e
    have polynomial : (s-t)*(s*t-1)=0 := by linear_combination e
    have notOne : s*t-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr step) (sub_pos.mpr pt)]
    have st := sub_eq_zero.mp ((mul_eq_zero.mp polynomial).resolve_right notOne)
    subst t; have rat := fixed.2.symm; change _=rr Y at rat
    dsimp only [rr] at rat; rw [all 2 (by decide),all 1 (by decide),all 0 (by decide)] at rat
    have h := rat.trans other.2; field_simp at h
    have prod : s*(s^2-1)*(u-x)=0 := by linear_combination s*h
    have ps := zero_lt_one.trans step
    have notZero : s*(s^2-1) ≠ 0 := mul_ne_zero ps.ne' (by nlinarith [sq_nonneg (s-1)])
    have ux := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left notZero)
    subst u; have l := all 0 (by decide); have m := all 1 (by decide); dsimp [Y,rate] at l m
    field_simp at l m; have e : x*(s-1)*(b-d)=0 := by linear_combination m-l
    have nz := mul_ne_zero px.ne' (sub_ne_zero.mpr step.ne')
    have bd := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)
    exact ⟨by rw [bd] at l; linarith,bd,rfl,rfl⟩
  · intro c u t pu pt j; dsimp [rate]; field_simp

end MathlibExt.Probability.FourSettingOddsRampInverse
