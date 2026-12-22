/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Node-depth inverse tails and representative excursions under protracted speciation

Look backwards from the sampling time. For a single incipient or good founder, `p` and `q`
are the respective probabilities of no good tip. At horizon zero these are **one and zero**.
For the absence of *any* extant tip the initial probabilities are instead **zero and zero**.
The two founder-absence pairs solve the same backward equations with different initial values.
In the variables `X = (1-p)W` and `Y = (1-q)W` the system is linear.

For representative tips we distinguish the first extant descendant from the first *eligible*
extant descendant. The product-law calculation starts from independent marked excursions;
it does not assert the contour representation of the underlying branching tree.

Reference: A. Lambert, H. Morlon and R. S. Etienne, *The reconstructed tree in the lineage-based
model of protracted speciation*, arXiv:1301.5512v1, §§2, 5 and 6.
-/

@[expose] public section

namespace ProtractedSpeciation

open Real Set MeasureTheory
open scoped ENNReal

private lemma primitive_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f t) (Ici 0) t := by
  let g (x : ℝ) := f (max x 0)
  have hg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    (fun x => le_max_right x 0)
  have he {y : ℝ} (hy : 0 ≤ y) : (∫ s in (0 : ℝ)..y, f s) = ∫ s in (0 : ℝ)..y, g s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hy]
    exact fun x hx => by simp [g, max_eq_left hx.1]
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simpa only [g, max_eq_left ht] using hd.hasDerivWithinAt.congr_of_mem (fun _ hy => he hy) ht

/-- The first-event expression at backward time `t` is the no-event terminal value `c`
plus the first-event gains, with survival factor from `s` to `t` equal to
`exp(−∫ₛᵗ loss)`. Written with an integrating factor, it is
`exp(−∫₀ᵗ loss) (c + ∫₀ᵗ exp(∫₀ˢ loss) gain(s) ds)`. The definition is total for real inputs;
its waiting-time interpretation uses nonnegative integrable rates and `t ≥ 0`.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §§2.1, 6.2, Eq. (22);
first-event integral form derived here. -/
noncomputable def firstEventResponse (loss gain : ℝ → ℝ) (c t : ℝ) : ℝ :=
  exp (-(∫ s in (0 : ℝ)..t, loss s)) *
    (c + ∫ s in (0 : ℝ)..t, exp (∫ u in (0 : ℝ)..s, loss u) * gain s)

private lemma response_deriv {loss gain : ℝ → ℝ} (hl : ContinuousOn loss (Ici 0))
    (hg : ContinuousOn gain (Ici 0)) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (firstEventResponse loss gain c)
      (gain t - loss t * firstEventResponse loss gain c t) (Ici 0) t := by
  let L (y : ℝ) := ∫ s in (0 : ℝ)..y, loss s
  have dL {y : ℝ} (hy : 0 ≤ y) : HasDerivWithinAt L (loss y) (Ici 0) y := primitive_deriv hl hy
  have hL : ContinuousOn L (Ici 0) := fun _ hy => (dL hy).continuousWithinAt
  have hgain := primitive_deriv (hL.rexp.mul hg) ht
  have hc : exp (-L t) * exp (L t) = 1 := by rw [← Real.exp_add]; simp
  apply ((dL ht).neg.exp.mul (hgain.const_add c)).congr_deriv
  change _ = gain t - loss t * (exp (-L t) * _)
  simp only [Pi.mul_apply, Pi.neg_apply]
  linear_combination gain t * hc

/-- For backward-time continuous rates `b, λ, m, d` and continuous `p, q` on `[0,∞)`,
suppose the no-good-tip functions obey the two first-event recursions there. An incipient
founder has total event rate `λ+m+b`, terminal value one and gain `m+λq+bp²`; a good founder
has total rate `d+b`, terminal value zero and gain `d+bpq`. Thus `p(0)=1`, `q(0)=0`, and
`p′=−(λ+m+b)p+λq+m+bp²`, `q′=−(d+b)q+d+bpq`, with right derivatives at zero. The common
birth rate is `b`. The integral-to-differential implication also holds for signed coefficients.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §2.1 and Eqs. (21)–(22);
the terminal values here follow the no-good-tip events rather than the printed initial values. -/
theorem good_backward_equations {b l m d p q : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0)) (hl : ContinuousOn l (Ici 0)) (hm : ContinuousOn m (Ici 0))
    (hd : ContinuousOn d (Ici 0)) (hp : ContinuousOn p (Ici 0)) (hq : ContinuousOn q (Ici 0))
    (h₁ : EqOn p (firstEventResponse (fun s => l s + m s + b s)
      (fun s => m s + l s * q s + b s * p s ^ 2) 1) (Ici 0))
    (h₂ : EqOn q (firstEventResponse (fun s => d s + b s)
      (fun s => d s + b s * p s * q s) 0) (Ici 0)) :
    p 0 = 1 ∧ q 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt p (-(l t + m t + b t) * p t + l t * q t + m t + b t * p t ^ 2)
        (Ici 0) t ∧
      HasDerivWithinAt q (-(d t + b t) * q t + d t + b t * p t * q t) (Ici 0) t := by
  refine ⟨by simpa [firstEventResponse] using h₁ (show (0 : ℝ) ∈ Ici 0 from le_rfl),
    by simpa [firstEventResponse] using h₂ (show (0 : ℝ) ∈ Ici 0 from le_rfl), ?_⟩
  intro t ht
  constructor
  · have h := response_deriv (loss := fun s => l s + m s + b s)
      (gain := fun s => m s + l s * q s + b s * p s ^ 2) ((hl.add hm).add hb)
      ((hm.add (hl.mul hq)).add (hb.mul (hp.pow 2))) 1 ht
    apply (h.congr_of_mem h₁ ht).congr_deriv
    rw [← h₁ ht]; ring
  · have h := response_deriv (loss := fun s => d s + b s)
      (gain := fun s => d s + b s * p s * q s) (hd.add hb) (hd.add ((hb.mul hp).mul hq)) 0 ht
    apply (h.congr_of_mem h₂ ht).congr_deriv
    rw [← h₂ ht]; ring

/-- `exp(∫₀ʸ b(s)(1−p(s)) ds)`, the reciprocal of the zero-event probability.
For backward time `y ≥ 0` in the Markov model, `b` is the common birth rate. If `p` is the
incipient founder's probability of no extant tip this is `W`; if `p` is its probability of no
good extant tip this is `Wᵍ`. The expression is defined for arbitrary real functions and
oriented intervals; the stochastic interpretation presupposes an integrable intensity.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §§5.2 and 6.2, Eqs. (9) and (21). -/
noncomputable def inverseTailFromAbsence (b p : ℝ → ℝ) (y : ℝ) : ℝ :=
  exp (∫ s in (0 : ℝ)..y, b s * (1 - p s))

private lemma tail_deriv {b p : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) (hp : ContinuousOn p (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (inverseTailFromAbsence b p)
      (inverseTailFromAbsence b p t * (b t * (1 - p t))) (Ici 0) t :=
  (primitive_deriv (hb.mul (continuousOn_const.sub hp)) ht).exp

/-- For real coefficients `b, λ, m, d` set `ν=λ+m`. Given characteristic roots `α<β`
with `α<0`, the good-tip expression for `β=0` is `1+bλ(e^(αy)−1−αy)/α²`;
for `β≠0` it is `d(ν−b)/(αβ) + bλ(α exp(βy)−β exp(αy))/(αβ(β−α))`.
This formula is defined for all real inputs, with Lean's total division; its meaning as the
solution on `y ≥ 0` under the corrected backward equations is proved below.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, Proposition 6.3, Eqs. (23)–(24). -/
noncomputable def goodScaleFormula (b l m d α β y : ℝ) : ℝ :=
  if β = 0 then 1 + b * l / α ^ 2 * (exp (α * y) - 1 - α * y)
  else d * (l + m - b) / (α * β) +
    b * l * (α * exp (β * y) - β * exp (α * y)) / (α * β * (β - α))

private lemma expMode (r t : ℝ) : HasDerivAt (fun y => exp (r * y)) (exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

private lemma same_of_deriv {f g v : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (v t) (Ici 0) t)
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (v t) (Ici 0) t) (h₀ : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  apply (convex_Ici (0 : ℝ)).eqOn_of_fderivWithin_eq
    (fun t ht => (hf t ht).differentiableWithinAt) (fun t ht => (hg t ht).differentiableWithinAt)
    (uniqueDiffOn_Ici 0) _ (show (0 : ℝ) ∈ Ici 0 from le_rfl) h₀
  intro t ht
  rw [(hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ t ht),
    (hg t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ t ht)]

private lemma eigenmode {b l n d r : ℝ} {X Y : ℝ → ℝ} (hr : (r + d) * (r + n - b) = b * l)
    (hX : ∀ t ≥ 0, HasDerivWithinAt X ((b - n) * X t + l * Y t) (Ici 0) t)
    (hY : ∀ t ≥ 0, HasDerivWithinAt Y (b * X t - d * Y t) (Ici 0) t) :
    ∀ t ≥ 0, (r + d) * X t + l * Y t = ((r + d) * X 0 + l * Y 0) * exp (r * t) := by
  let L t := (r + d) * X t + l * Y t
  have hL (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt L (r * L t) (Ici 0) t := by
    apply (((hX t ht).const_mul (r + d)).add ((hY t ht).const_mul l)).congr_deriv
    dsimp [L]; linear_combination -X t * hr
  have hconst : EqOn (fun t => L t * exp (-r * t)) (fun _ => L 0) (Ici 0) := by
    apply same_of_deriv (v := fun _ => 0)
    · intro t ht
      apply ((hL t ht).mul (expMode (-r) t).hasDerivWithinAt).congr_deriv
      ring
    · exact fun t _ => hasDerivWithinAt_const t _ (L 0)
    · simp
  intro t ht
  have h := congrArg (· * exp (r * t)) (hconst ht)
  simpa [mul_assoc, ← Real.exp_add, neg_mul] using h

private lemma scaleFormula_deriv {b l m d α β : ℝ} (ha : α ≠ 0) (hab : α < β) (t : ℝ) :
    HasDerivAt (goodScaleFormula b l m d α β)
      (b * l * (exp (β * t) - exp (α * t)) / (β - α)) t := by
  have hd := (sub_pos.mpr hab).ne'
  unfold goodScaleFormula
  by_cases hz : β = 0
  · subst β
    simp only [zero_mul, Real.exp_zero, zero_sub]
    have h := ((((expMode α t).sub_const 1).sub ((hasDerivAt_id t).const_mul α)).const_mul
      (b * l / α ^ 2)).const_add 1
    apply h.congr_deriv
    field_simp; ring
  · simp only [ite_eq_right hz]
    have h := ((((expMode β t).const_mul α).sub ((expMode α t).const_mul β)).const_mul
      (b * l)).div_const (α * β * (β - α))
    apply (h.const_add (d * (l + m - b) / (α * β))).congr_deriv
    field_simp

private lemma inverseTail_mode_deriv {b l m d α β : ℝ} {p q : ℝ → ℝ}
    (hab : α < β) (hs : α + β = b - (l + m) - d) (hp : α * β = d * (l + m - b) - b * l)
    (hq₀ : q 0 = 0)
    (h₁ : ∀ t ≥ 0, HasDerivWithinAt p
      (-(l + m + b) * p t + l * q t + m + b * p t ^ 2) (Ici 0) t)
    (h₂ : ∀ t ≥ 0, HasDerivWithinAt q (-(d + b) * q t + d + b * p t * q t) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (inverseTailFromAbsence (fun _ => b) p)
      (b * (((β + d) * (1 - p 0) + l) * exp (β * t) -
        ((α + d) * (1 - p 0) + l) * exp (α * t)) / (β - α)) (Ici 0) t := by
  let W := inverseTailFromAbsence (fun _ => b) p
  let X t := (1 - p t) * W t
  let Y t := (1 - q t) * W t
  have hW (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt W (W t * (b * (1 - p t))) (Ici 0) t :=
    tail_deriv continuousOn_const (fun u hu => (h₁ u hu).continuousWithinAt) ht
  have hX (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt X ((b - (l + m)) * X t + l * Y t) (Ici 0) t := by
    apply (((h₁ t ht).const_sub 1).mul (hW t ht)).congr_deriv
    dsimp only [X, Y]; ring
  have hY (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt Y (b * X t - d * Y t) (Ici 0) t := by
    apply (((h₂ t ht).const_sub 1).mul (hW t ht)).congr_deriv
    dsimp only [X, Y]; ring
  have hx : X 0 = 1 - p 0 := by simp [X, W, inverseTailFromAbsence]
  have hy : Y 0 = 1 := by simp [Y, W, inverseTailFromAbsence, hq₀]
  have ea := eigenmode (r := α) (by linear_combination α * hs - hp) hX hY t ht
  have eb := eigenmode (r := β) (by linear_combination β * hs - hp) hX hY t ht
  apply (hW t ht).congr_deriv
  apply (eq_div_iff (sub_pos.mpr hab).ne').2
  calc
    _ = b * (((β + d) * X t + l * Y t) - ((α + d) * X t + l * Y t)) := by dsimp [X]; ring
    _ = _ := by rw [ea, eb, hx, hy, mul_one]

/-- Assume real constant coefficients and the two corrected backward ODEs on `[0,∞)` with
`p(0)=1, q(0)=0`. Suppose `α<β` and `α<0` are characteristic roots, specified by their sum
`b−(λ+m)−d` and product `d(λ+m−b)−bλ`. Then the integral inverse tail of Eq. (21) equals
`goodScaleFormula` everywhere on `[0,∞)`, including when `β=0`. The functions need not be
specified on negative times. No closed form, third-order ODE or uniqueness assumption is input.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §§5.3 and 6.2, Eqs. (21)–(24),
with the no-good-tip initial values from §2.1. -/
theorem goodInverseTail_eq_formula {b l m d α β : ℝ} {p q : ℝ → ℝ}
    (ha : α < 0) (hab : α < β) (hs : α + β = b - (l + m) - d)
    (hp : α * β = d * (l + m - b) - b * l) (hp₀ : p 0 = 1) (hq₀ : q 0 = 0)
    (h₁ : ∀ t ≥ 0, HasDerivWithinAt p
      (-(l + m + b) * p t + l * q t + m + b * p t ^ 2) (Ici 0) t)
    (h₂ : ∀ t ≥ 0, HasDerivWithinAt q (-(d + b) * q t + d + b * p t * q t) (Ici 0) t) :
    EqOn (inverseTailFromAbsence (fun _ => b) p) (goodScaleFormula b l m d α β) (Ici 0) := by
  apply same_of_deriv (v := fun t => b * l * (exp (β * t) - exp (α * t)) / (β - α))
  · intro t ht
    apply (inverseTail_mode_deriv hab hs hp hq₀ h₁ h₂ t ht).congr_deriv
    rw [hp₀]; ring
  · exact fun t _ => (scaleFormula_deriv ha.ne hab t).hasDerivWithinAt
  · simp only [inverseTailFromAbsence, intervalIntegral.integral_same, Real.exp_zero]
    by_cases hz : β = 0
    · simp [goodScaleFormula, hz]
    · simp only [goodScaleFormula, ite_eq_right hz, mul_zero, Real.exp_zero, mul_one]
      rw [show d * (l + m - b) = α * β + b * l by linarith [hp]]
      have hne := ha.ne
      have hdiff := (sub_pos.mpr hab).ne'
      field_simp
      ring

/-- Write `ν=λ+m` for the total incipient-stage exit rate. For the common birth rate `b`,
completion rate `λ`, incipient and good death rates `m,d`, and distinct nonzero roots `α<β`,
the noncritical all-species expression is `dν/(αβ) + b(α+λ+d)e^(αy)/(α(α−β)) +
b(β+λ+d)e^(βy)/(β(β−α))`. Defined on all reals with totalized division, it describes the
all-species inverse tail only under the backward equations and root hypotheses below.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, Proposition 5.1, Eq. (13). -/
noncomputable def allScaleFormula (b l m d α β y : ℝ) : ℝ :=
  d * (l + m) / (α * β) + b * (α + l + d) / (α * (α - β)) * exp (α * y) +
    b * (β + l + d) / (β * (β - α)) * exp (β * y)

/-- Given constant real coefficients, let `p,q` solve the two backward equations on `[0,∞)`
with `p(0)=q(0)=0`, the terminal absence probabilities for **all** extant tips. Let `α<0`
and `α<β` with `α+β=b−(λ+m)−d` and `αβ=d(λ+m−b)−bλ`. Assume `d(λ+m−b)−bλ ≠ 0`.
Then the integral inverse tail of Eq. (9) agrees with the three-term exponential formula
`allScaleFormula` on the entire nonnegative half-line. No initial slope is assumed.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §§5.2–5.3, Eqs. (9)–(10),
Proposition 5.1, Eq. (13). -/
theorem allInverseTail_eq_formula {b l m d α β : ℝ} {p q : ℝ → ℝ}
    (ha : α < 0) (hab : α < β) (hs : α + β = b - (l + m) - d)
    (hp : α * β = d * (l + m - b) - b * l) (hn : d * (l + m - b) - b * l ≠ 0)
    (hp₀ : p 0 = 0) (hq₀ : q 0 = 0)
    (h₁ : ∀ t ≥ 0, HasDerivWithinAt p
      (-(l + m + b) * p t + l * q t + m + b * p t ^ 2) (Ici 0) t)
    (h₂ : ∀ t ≥ 0, HasDerivWithinAt q (-(d + b) * q t + d + b * p t * q t) (Ici 0) t) :
    EqOn (inverseTailFromAbsence (fun _ => b) p) (allScaleFormula b l m d α β) (Ici 0) := by
  have hα := ha.ne
  have hβ : β ≠ 0 := fun h => hn (by simpa [h] using hp.symm)
  have hβα := (sub_pos.mpr hab).ne'
  have hαβ := sub_ne_zero.mpr hab.ne
  apply same_of_deriv (v := fun t =>
    b * ((β + l + d) * exp (β * t) - (α + l + d) * exp (α * t)) / (β - α))
  · intro t ht
    apply (inverseTail_mode_deriv hab hs hp hq₀ h₁ h₂ t ht).congr_deriv
    rw [hp₀]; ring
  · intro t _
    have h := ((expMode α t).const_mul (b * (α + l + d) / (α * (α - β)))).const_add
      (d * (l + m) / (α * β))
    have k := (expMode β t).const_mul (b * (β + l + d) / (β * (β - α)))
    apply (h.add k).hasDerivWithinAt.congr_deriv
    field_simp
    ring
  · simp only [inverseTailFromAbsence, intervalIntegral.integral_same, Real.exp_zero,
      allScaleFormula, mul_zero, mul_one]
    rw [show d * (l + m) = α * β + b * (d + l) by linear_combination -hp]
    field_simp
    ring

/-- With `b=λ=1, m=d=2` the roots are `−3,−1`. The right derivative of the noncritical
formula at zero is zero. For every `p` continuous on `[0,∞)` with the *printed* value
`p(0)=0`, the integral inverse tail instead has right derivative one. Hence the two functions
cannot agree on the half-line, regardless of how `p` behaves after zero.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, Eqs. (21)–(23);
the incompatibility at these rates is derived here. -/
theorem printed_initial_value_contradiction {p : ℝ → ℝ} (hc : ContinuousOn p (Ici 0))
    (h₀ : p 0 = 0) :
    derivWithin (goodScaleFormula 1 1 2 2 (-3) (-1)) (Ici 0) 0 = 0 ∧
    derivWithin (inverseTailFromAbsence (fun _ => 1) p) (Ici 0) 0 = 1 ∧
    ¬ EqOn (inverseTailFromAbsence (fun _ => 1) p)
      (goodScaleFormula 1 1 2 2 (-3) (-1)) (Ici 0) := by
  have h := scaleFormula_deriv (b := 1) (l := 1) (m := 2) (d := 2)
    (α := -3) (β := -1) (by norm_num) (by norm_num) 0
  have h' : HasDerivWithinAt (goodScaleFormula 1 1 2 2 (-3) (-1)) 0 (Ici 0) 0 := by
    simpa using h.hasDerivWithinAt
  have k : HasDerivWithinAt (inverseTailFromAbsence (fun _ => 1) p) 1 (Ici 0) 0 := by
    simpa [inverseTailFromAbsence, h₀] using
      tail_deriv (b := fun _ => 1) continuousOn_const hc le_rfl
  have hu := uniqueDiffOn_Ici (0 : ℝ) 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  refine ⟨h'.derivWithin hu, k.derivWithin hu, fun he => ?_⟩
  have bad := (h'.congr_of_mem he (show (0 : ℝ) ∈ Ici 0 from le_rfl)).derivWithin hu
  rw [k.derivWithin hu] at bad
  exact one_ne_zero bad

/-- For a good ancestor `a`, given extant descendants in ultimogeniture order and an allele
map with decidable equality, return `a` itself if extant; otherwise inspect only the *first*
descendant. Return that descendant if its allele agrees with `a`'s, and `none` otherwise.
In particular the empty list has no representative for an extinct ancestor.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, Definition 2.2 and Figure 2. -/
def representative {S A : Type*} [DecidableEq A] (a : S) (alive : Bool) (desc : List S)
    (allele : S → A) : Option S :=
  if alive then some a else desc.head?.filter (fun x => decide (allele x = allele a))

/-- For any good ancestor, Boolean extant status, ordered extant descendants, and allele map
to a type with decidable equality, `x` is returned exactly if the ancestor is alive and `x`
is that ancestor, or the ancestor is extinct and `x` is its first extant descendant with the
*additional* condition that it carries the ancestral allele. Later matches do not qualify.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, Definition 2.2. -/
theorem representative_eq_some_iff {S A : Type*} [DecidableEq A] (a x : S) (alive : Bool)
    (desc : List S) (allele : S → A) : representative a alive desc allele = some x ↔
    (alive = true ∧ a = x) ∨ (alive = false ∧ desc.head? = some x ∧ allele x = allele a) := by
  cases alive <;> cases desc <;> simp [representative, Option.filter_eq_some_iff]

/-- In an excursion ending at a tip whose newly visited ancestral indices are `0,…,J`, let
`U i` be maturity age and `A i` undershoot. Failure of the representative mark (some `U i ≤ A i`)
is equivalent to *every* `U i > A i` on that range. The endpoint and equality are included in
the success event, even for `J=0`.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §6.3, criterion immediately before
Proposition 6.4; its complementary event is derived here. -/
theorem skipped_iff_all_immature (J : ℕ) (U A : ℕ → ℝ) :
    (¬ ∃ i ≤ J, U i ≤ A i) ↔ ∀ i ≤ J, A i < U i := by simp

private lemma block_law {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] {hit miss : Set S} (hh : MeasurableSet hit) (hm : MeasurableSet miss)
    (hd : Disjoint hit miss) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n : ℕ, w n ∈ hit ∧ ∀ i < n, w i ∈ miss} =
      ν hit / (1 - ν miss) := by
  classical
  let C (n : ℕ) := (Finset.range (n + 1) : Set ℕ).pi (fun i => if i = n then hit else miss)
  have cmem {n : ℕ} {w : ℕ → S} : w ∈ C n ↔ w n ∈ hit ∧ ∀ i < n, w i ∈ miss := by
    constructor
    · intro h
      refine ⟨by simpa using h n (by simp), fun i hi => ?_⟩
      simpa [hi.ne] using h i (Finset.mem_range.mpr (by omega))
    · rintro ⟨hhit, hmiss⟩ i hi
      by_cases he : i = n
      · subst i; simpa using hhit
      · have hi' := Finset.mem_range.mp hi
        simpa [he] using hmiss i (by omega)
  have hC (n : ℕ) : MeasurableSet (C n) := by
    apply MeasurableSet.pi (Finset.range (n + 1)).countable_toSet
    intro i _; split <;> assumption
  have hD : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    obtain ⟨hi₁, hi₂⟩ := cmem.mp hi
    obtain ⟨hj₁, hj₂⟩ := cmem.mp hj
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact Set.disjoint_left.mp hd hi₁ (hj₂ i hij)
    · exact Set.disjoint_left.mp hd hj₁ (hi₂ j hij)
  have hprob (n : ℕ) : (Measure.infinitePi (fun _ : ℕ => ν)) (C n) = ν hit * ν miss ^ n := by
    unfold C
    rw [Measure.infinitePi_pi, Finset.prod_range_succ]
    · have hprod : (∏ i ∈ Finset.range n, ν (if i = n then hit else miss)) = ν miss ^ n := by
        calc
          _ = ∏ _i ∈ Finset.range n, ν miss := by
            apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_range.mp hi).ne]
          _ = _ := by simp
      simp [hprod, mul_comm]
    · intro i _; split <;> assumption
  have he : {w | ∃ n : ℕ, w n ∈ hit ∧ ∀ i < n, w i ∈ miss} = ⋃ n, C n := by
    ext w; simp only [mem_ofPred_eq, mem_iUnion, cmem]
  rw [he, measure_iUnion hD hC]
  simp_rw [hprob]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]

/-- Let excursions be independent with the same probability law `ν`. For a real depth cutoff
`y`, assume the shallow successful and shallow unsuccessful events are measurable. Success
means `Uᵢ ≤ Aᵢ` for some newly visited ancestor `i ≤ J`. The probability that a finite block
ends in its first success and *all* its depths are strictly below `y` equals the single-excursion
shallow success probability divided by one minus the shallow failure probability. In the
failure term **all** `Uᵢ > Aᵢ`. No independence of depth and marks within an excursion is needed.
Probabilities use extended nonnegative reals; if shallow failure has mass one then shallow
success has mass zero and the totalized quotient is zero.

Sources: Lambert, Morlon & Etienne, arXiv:1301.5512v1, §6.3, Proposition 6.4, using its
preceding representative criterion and the first-success argument of Proposition 6.1. -/
theorem representative_block_law {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (H : S → ℝ) (J : S → ℕ) (U A : S → ℕ → ℝ) (y : ℝ)
    (hh : MeasurableSet {s | H s < y ∧ ∃ i ≤ J s, U s i ≤ A s i})
    (hm : MeasurableSet {s | H s < y ∧ ∀ i ≤ J s, A s i < U s i}) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n : ℕ,
      (H (w n) < y ∧ ∃ i ≤ J (w n), U (w n) i ≤ A (w n) i) ∧
      ∀ k < n, H (w k) < y ∧ ¬ ∃ i ≤ J (w k), U (w k) i ≤ A (w k) i} =
      ν {s | H s < y ∧ ∃ i ≤ J s, U s i ≤ A s i} /
        (1 - ν {s | H s < y ∧ ∀ i ≤ J s, A s i < U s i}) := by
  simp only [skipped_iff_all_immature]
  apply block_law ν hh hm
  apply Set.disjoint_left.mpr
  rintro s ⟨_, i, hi, hmat⟩ ⟨_, hskip⟩
  exact (not_lt_of_ge hmat) (hskip i hi)

end ProtractedSpeciation
