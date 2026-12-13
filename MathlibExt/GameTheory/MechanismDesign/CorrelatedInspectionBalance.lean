/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Count-based performance pay with a common inspection threshold -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CorrelatedInspectionBalance

/-- **Expected wage when only the number of favorable inspections is contractible.**
A worker assigns $x$ of one unit of effort to the first project and the rest to
the second. Each passes when its effort exceeds a unit-uniform draw. With chance
$t$ the two inspections use the same draw; otherwise use independent draws. Pay
$a,b,c$ for zero, one and two passes. Since expected passes sum to one, both
passes and neither pass have equal probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The mixture of inspection rules and the wage are specified here. -/
def wage (t a b c x : ℝ) :=
  let pair := t * min x (1 - x) + (1 - t) * x * (1 - x)
  a * pair + b * (1 - 2 * pair) + c * pair

/-- **A common inspection can enforce balance using success bonuses or failure bonuses.**
The worker additionally earns $v>0$ per unit of first-project effort. For any
common-draw probability $0≤t≤1$, a half-and-half assignment is a best reply
exactly when $t(a+c-2b)≥v$. Thus independent checks alone cannot implement
balance by any finite count wages. For $t>0$ and nonnegative wages the least
expected payroll at balance is $(1+t)v/(4t)$. Every minimum pays nothing for
one pass and divides $v/t$ arbitrarily between the zero- and two-pass checks.
If pay must be nondecreasing in passes, only the pure two-success bonus remains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4 and Definition 4.3.5, p. 83,
give the unilateral comparison and independent play. The implementation test is derived here. -/
theorem payroll (t v : ℝ) (mix : t ∈ Set.Icc 0 1) (vp : 0 < v) :
    let I := Set.Icc (0 : ℝ) 1; let W := wage t
    let fits := fun a b c => ∀ x ∈ I, v * x + W a b c x≤v / 2 + W a b c (1 / 2)
    (∀ a b c, fits a b c ↔ v≤t * (a + c - 2 * b)) ∧
      (t=0 → ∀ a b c,¬fits a b c) ∧
      (0<t → let B := v / t; let M := (1 + t) * B / 4
        (∀ a b c, 0≤a → 0≤b → 0≤c → fits a b c → M≤W a b c (1 / 2) ∧
          (W a b c (1 / 2)=M ↔ b=0 ∧ a + c=B)) ∧
          fits B 0 0 ∧ fits 0 0 B ∧
          ∀ a b c, 0≤a → a≤b → b≤c → fits a b c → W a b c (1 / 2)=M → a=0 ∧ b=0 ∧ c=B) := by
  intro I W fits; have tn := mix.1; have tu := mix.2
  have test a b c : fits a b c ↔ v≤t * (a + c - 2 * b) := by
    let K := a + c - 2 * b
    have hi d (dn : 0≤d) : (v / 2 + W a b c (1 / 2)) - (v * (1 / 2 + d) + W a b c (1 / 2 + d))=
        d * (t * K - v + (1 - t) * K * d) := by
      dsimp [W, wage, K]; rw [min_eq_right (show 1 - (1 / 2 + d)≤1 / 2 + d by linarith)]
      norm_num; ring
    have lo d (dn : 0≤d) : (v / 2 + W a b c (1 / 2)) - (v * (1 / 2 - d) + W a b c (1 / 2 - d))=
        d * (t * K + v + (1 - t) * K * d) := by
      dsimp [W, wage, K]; rw [min_eq_left (show 1 / 2 - d≤1 - (1 / 2 - d) by linarith)]
      norm_num; ring
    change _ ↔ v≤t * K; constructor
    · intro all; have one := all 1 ⟨zero_le_one, le_rfl⟩
      have e := hi (1 / 2) (by norm_num); norm_num at e
      have kp : 0<K := by
        by_contra! bad; nlinarith only [one, e, vp, mul_nonpos_of_nonneg_of_nonpos tn bad, bad]
      by_contra! no; let d := min (1 / 2) ((v - t * K) / (2 * (K + 1)))
      have den : 0<2 * (K + 1) := by linarith
      have pos : 0<d := lt_min (by norm_num) (div_pos (sub_pos.mpr no) den)
      have ub : d≤1 / 2 := min_le_left ..
      have cap := (le_div_iff₀ den).1 (show d≤(v - t * K) / (2 * (K + 1)) from min_le_right ..)
      have inside : t * K - v + (1 - t) * K * d<0 := by
        nlinarith only [cap, pos, no, mul_nonneg (mul_nonneg tn kp.le) pos.le, mul_pos kp pos]
      have comp := all (1 / 2 + d) ⟨by linarith, by linarith⟩
      linarith only [comp, hi d pos.le, mul_neg_of_pos_of_neg pos inside]
    · intro valid x hx; have kp : 0≤K := by
        by_contra! bad; nlinarith only [vp, valid, mul_nonpos_of_nonneg_of_nonpos tn bad.le]
      rcases le_total (1 / 2) x with l|r
      · have d : 0≤x - 1 / 2 := sub_nonneg.mpr l; have e := hi _ d
        rw [add_sub_cancel] at e
        nlinarith only [e, mul_nonneg d (show 0≤t * K - v + (1 - t) * K * (x - 1 / 2) by
          linarith only [valid, mul_nonneg (mul_nonneg (sub_nonneg.mpr tu) kp) d])]
      · have d : 0≤1 / 2 - x := sub_nonneg.mpr r; have e := lo _ d
        rw [sub_sub_cancel] at e
        nlinarith only [e, mul_nonneg d (show 0≤t * K + v + (1 - t) * K * (1 / 2 - x) by
          linarith only [valid, vp, mul_nonneg (mul_nonneg (sub_nonneg.mpr tu) kp) d])]
  refine ⟨test, ?_, ?_⟩
  · intro e a b c h; have f := (test ..).1 h; rw [e, zero_mul] at f; linarith
  · intro tp B M; have id : B * t=v := div_mul_cancel₀ _ tp.ne'
    have api a b c (bn : 0≤b) (fit : fits a b c) : M≤W a b c (1 / 2) ∧
        (W a b c (1 / 2)=M ↔ b=0 ∧ a + c=B) := by
      have coef : B≤a + c - 2 * b := (div_le_iff₀ tp).2 (by linarith only [(test ..).1 fit])
      have form : W a b c (1 / 2) - M=b + (1 + t) / 4 * (a + c - 2 * b - B) := by
        dsimp [W, wage, M]; norm_num; ring
      have pos : 0<(1 + t) / 4 := by linarith
      have s := mul_nonneg pos.le (sub_nonneg.mpr coef)
      refine ⟨by linarith only [form, bn, s], ?_, ?_⟩
      · intro eq; have z : b=0 := by linarith only [form, s, bn, eq]
        refine ⟨z, ?_⟩; by_contra ne
        have lt : B<a + c - 2 * b := lt_of_le_of_ne coef (by
          intro e; exact ne (by linarith only [e, z]))
        linarith only [form, eq, mul_pos pos (sub_pos.mpr lt), bn]
      · rintro ⟨z, y⟩; have gap : a + c - 2 * b - B=0 := by linarith only [y, z]
        linarith only [form, z, congrArg ((1 + t) / 4*·) gap]
    refine ⟨fun a b c _ bn _ fit => api a b c bn fit, (test ..).2 ?_, (test ..).2 ?_, ?_⟩
    · linarith only [id]
    · linarith only [id]
    · intro a b c an ab _ fit eq; obtain ⟨z, s⟩ := (api a b c (an.trans ab) fit).2.1 eq
      exact ⟨by linarith, z, by linarith⟩

end MathlibExt.GameTheory.CorrelatedInspectionBalance
