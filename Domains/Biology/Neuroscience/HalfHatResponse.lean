/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference-of-sigmoids half-hat response in the olfactory bulb

At fixed odor concentration, affinity determines the effective input strength. Direct mitral-cell
activation and periglomerular activation are Hill responses to the same input. The model's mitral
output subtracts the latter from the former. The unit-cooperativity analysis below is derived
from the model; it is not attributed to the source.

## Reference

* T. A. Cleland and P. Sethupathy, *Non-topographical contrast enhancement in the olfactory
  bulb*, BMC Neuroscience 7, 7 (2006), Methods, “Illustrative model of NTCE”, Eqs. (1)–(2),
  [doi:10.1186/1471-2202-7-7](https://doi.org/10.1186/1471-2202-7-7).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Domains.Biology.Neuroscience.HalfHatResponse

/-- The positive maximum activation, half-activation input, and Hill cooperativity of one cell
population. The half-activation input and the effective input have the same units.
Source: Cleland and Sethupathy (2006), Eq. (1). -/
structure HillParameters where
  /-- Maximal direct activation $K$. -/
  gain : ℝ
  /-- Half-activation input $Y_{1/2}$. -/
  halfActivation : ℝ
  /-- The Hill exponent $m$. -/
  cooperativity : ℝ
  /-- The maximal activation is positive. -/
  gain_pos : 0 < gain
  /-- The half-activation input is positive. -/
  halfActivation_pos : 0 < halfActivation
  /-- The Hill exponent is positive. -/
  cooperativity_pos : 0 < cooperativity

/-- Direct activation at positive input $A$ is $K/(1+(Y_{1/2}/A)^m)$, using a real power.
Outside positive inputs the Lean expression is total, but no physical response is specified
there. Source: Cleland and Sethupathy (2006), Eq. (1). -/
def hillActivation (p : HillParameters) (A : ℝ) : ℝ :=
  p.gain / (1 + (p.halfActivation / A) ^ p.cooperativity)

/-- For positive input the net mitral output is direct mitral excitation minus periglomerular
inhibition. The source studies the regime `e.gain > i.gain` and
`e.halfActivation < i.halfActivation`. Source: Cleland and Sethupathy (2006), Eq. (2). -/
def mitralOutput (e i : HillParameters) (A : ℝ) : ℝ :=
  hillActivation e A - hillActivation i A

/-- The unit-cooperativity response $K_e A/(A+Y_e)-K_i A/(A+Y_i)$. This rational expression also
provides its continuous extension to $A=0$ when the half-activation inputs are positive.
Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
def unitResponse (Ke Ki Ye Yi A : ℝ) : ℝ :=
  Ke * A / (A + Ye) - Ki * A / (A + Yi)

/-- At positive input the two-sigmoid output with both exponents equal to one agrees with the
rational unit-cooperativity response. Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
theorem mitralOutput_eq_unitResponse (e i : HillParameters) {A : ℝ} (hA : 0 < A)
    (he : e.cooperativity = 1) (hi : i.cooperativity = 1) :
    mitralOutput e i A = unitResponse e.gain i.gain e.halfActivation i.halfActivation A := by
  have heA := add_pos hA e.halfActivation_pos
  have hiA := add_pos hA i.halfActivation_pos
  have he' : 1 + e.halfActivation / A ≠ 0 := (add_pos zero_lt_one
    (div_pos e.halfActivation_pos hA)).ne'
  have hi' : 1 + i.halfActivation / A ≠ 0 := (add_pos zero_lt_one
    (div_pos i.halfActivation_pos hA)).ne'
  simp only [mitralOutput, hillActivation, unitResponse, he, hi, Real.rpow_one]
  field_simp [hA.ne', heA.ne', hiA.ne', he', hi']

variable {Ke Ki Ye Yi : ℝ}

/-- With $K_e>K_i>0$ and $0<Y_e<Y_i$, the unit-cooperativity response is strictly positive on
positive inputs. Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
theorem unitResponse_pos (hKi : 0 < Ki) (hK : Ki < Ke) (hYe : 0 < Ye) (hY : Ye < Yi)
    {A : ℝ} (hA : 0 < A) : 0 < unitResponse Ke Ki Ye Yi A := by
  have hYi := hYe.trans hY
  have hd := add_pos hA hYe
  have hd' := add_pos hA hYi
  rw [unitResponse, sub_pos, div_lt_div_iff₀ hd' hd]
  have h := mul_lt_mul_of_pos_right hK hA
  have h' := mul_pos (mul_pos hKi hA) (sub_pos.mpr hY)
  nlinarith [mul_pos (sub_pos.mpr h) hd']

/-- With positive half-activation inputs, the unit-cooperativity response tends to zero as the
input tends to zero from the right. Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
theorem tendsto_unitResponse_zero (hYe : 0 < Ye) (hYi : 0 < Yi) :
    Tendsto (unitResponse Ke Ki Ye Yi) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hterm (K Y : ℝ) (hY : 0 < Y) :
      Tendsto (fun A : ℝ => K * A / (A + Y)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun A : ℝ => K * A) (𝓝 0) (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    have hden : Tendsto (fun A : ℝ => A + Y) (𝓝 0) (𝓝 (0 + Y)) :=
      tendsto_id.add tendsto_const_nhds
    have h := hnum.div hden (show (0 : ℝ) + Y ≠ 0 by simpa using hY.ne')
    change Tendsto (fun A : ℝ => K * A / (A + Y)) (𝓝 0) (𝓝 (K * 0 / (0 + Y))) at h
    simpa only [mul_zero, zero_div] using h
  unfold unitResponse
  have h := ((hterm Ke Ye hYe).sub (hterm Ki Yi hYi)).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [sub_zero] using h

/-- With positive half-activation inputs, the unit-cooperativity response tends to $K_e-K_i$
as the input tends to positive infinity. Derived here from Cleland and Sethupathy (2006), Eq. (2).
-/
theorem tendsto_unitResponse_atTop (hYe : 0 < Ye) (hYi : 0 < Yi) :
    Tendsto (unitResponse Ke Ki Ye Yi) atTop (𝓝 (Ke - Ki)) := by
  have hterm (K Y : ℝ) (hY : 0 < Y) :
      Tendsto (fun A : ℝ => K * A / (A + Y)) atTop (𝓝 K) := by
    have htop : Tendsto (fun A : ℝ => A + Y) atTop atTop :=
      tendsto_atTop_mono (fun A => le_add_of_nonneg_right hY.le) tendsto_id
    have hlim : Tendsto (fun A : ℝ => K * Y / (A + Y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    have hlim' : Tendsto (fun A : ℝ => K - K * Y / (A + Y)) atTop (𝓝 K) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    apply hlim'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    field_simp [(add_pos hA hY).ne']; ring
  exact (hterm Ke Ye hYe).sub (hterm Ki Yi hYi)

/-- The unit-cooperativity turning input in the regime $K_eY_e<K_iY_i$ is
$(\sqrt{K_eY_e}\,Y_i-\sqrt{K_iY_i}\,Y_e)/(\sqrt{K_iY_i}-\sqrt{K_eY_e})$.
Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
def turningInput (Ke Ki Ye Yi : ℝ) : ℝ :=
  (Real.sqrt (Ke * Ye) * Yi - Real.sqrt (Ki * Yi) * Ye) /
    (Real.sqrt (Ki * Yi) - Real.sqrt (Ke * Ye))

private theorem hasDerivAt_unitTerm (K Y A : ℝ) (h : A + Y ≠ 0) :
    HasDerivAt (fun x : ℝ => K * x / (x + Y)) (K * Y / (A + Y) ^ 2) A := by
  convert ((hasDerivAt_id' A).const_mul K).div ((hasDerivAt_id' A).add_const Y) h using 1
  ring

private theorem hasDerivAt_unitResponse (hYe : 0 < Ye) (hYi : 0 < Yi) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (unitResponse Ke Ki Ye Yi)
      (Ke * Ye / (A + Ye) ^ 2 - Ki * Yi / (A + Yi) ^ 2) A :=
  (hasDerivAt_unitTerm _ _ _ (add_pos hA hYe).ne').sub
    (hasDerivAt_unitTerm _ _ _ (add_pos hA hYi).ne')

private theorem turningNumerator_pos (hKi : 0 < Ki) (hK : Ki < Ke)
    (hYe : 0 < Ye) (hY : Ye < Yi) :
    0 < Real.sqrt (Ke * Ye) * Yi - Real.sqrt (Ki * Yi) * Ye := by
  have hYi := hYe.trans hY
  have hKe := hKi.trans hK
  rw [sub_pos, ← sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hYe.le)
    (mul_nonneg (Real.sqrt_nonneg _) hYi.le), mul_pow, mul_pow,
    Real.sq_sqrt (mul_pos hKi hYi).le, Real.sq_sqrt (mul_pos hKe hYe).le]
  have h : Ki * Ye < Ke * Yi :=
    (mul_lt_mul_of_pos_right hK hYe).trans (mul_lt_mul_of_pos_left hY hKe)
  nlinarith [mul_pos (mul_pos hYe hYi) (sub_pos.mpr h)]

private theorem deriv_unitResponse_factor (hKe : 0 < Ke) (hKi : 0 < Ki)
    (hYe : 0 < Ye) (hYi : 0 < Yi) {A : ℝ} (hA : 0 < A) :
    deriv (unitResponse Ke Ki Ye Yi) A =
      ((Real.sqrt (Ke * Ye) * (A + Yi) - Real.sqrt (Ki * Yi) * (A + Ye)) *
        (Real.sqrt (Ke * Ye) * (A + Yi) + Real.sqrt (Ki * Yi) * (A + Ye))) /
        ((A + Ye) ^ 2 * (A + Yi) ^ 2) := by
  rw [(hasDerivAt_unitResponse hYe hYi hA (Ke := Ke) (Ki := Ki)).deriv]
  let e := Real.sqrt (Ke * Ye)
  let i := Real.sqrt (Ki * Yi)
  change Ke * Ye / (A + Ye) ^ 2 - Ki * Yi / (A + Yi) ^ 2 =
    ((e * (A + Yi) - i * (A + Ye)) * (e * (A + Yi) + i * (A + Ye))) /
      ((A + Ye) ^ 2 * (A + Yi) ^ 2)
  have he : e ^ 2 = Ke * Ye := Real.sq_sqrt (mul_pos hKe hYe).le
  have hi : i ^ 2 = Ki * Yi := Real.sq_sqrt (mul_pos hKi hYi).le
  rw [← he, ← hi]
  field_simp [(add_pos hA hYe).ne', (add_pos hA hYi).ne']; ring

private theorem deriv_unitResponse_sign (hKe : 0 < Ke) (hKi : 0 < Ki)
    (hYe : 0 < Ye) (hYi : 0 < Yi) {A : ℝ} (hA : 0 < A) :
    let d := Real.sqrt (Ke * Ye) * (A + Yi) - Real.sqrt (Ki * Yi) * (A + Ye)
    (0 < deriv (unitResponse Ke Ki Ye Yi) A ↔ 0 < d) ∧
      (deriv (unitResponse Ke Ki Ye Yi) A < 0 ↔ d < 0) := by
  dsimp
  rw [deriv_unitResponse_factor hKe hKi hYe hYi hA]
  have hsum := add_pos (mul_pos (Real.sqrt_pos.2 (mul_pos hKe hYe)) (add_pos hA hYi))
    (mul_pos (Real.sqrt_pos.2 (mul_pos hKi hYi)) (add_pos hA hYe))
  have hden := mul_pos (pow_pos (add_pos hA hYe) 2) (pow_pos (add_pos hA hYi) 2)
  constructor
  · simp only [lt_div_iff₀ hden, zero_mul, mul_pos_iff_of_pos_right hsum]
  · rw [div_lt_iff₀ hden, zero_mul]
    constructor
    · intro h
      by_contra! hn
      exact not_lt_of_ge (mul_nonneg hn hsum.le) h
    · exact fun h => mul_neg_of_neg_of_pos h hsum

/-- If $K_e>K_i>0$, $0<Y_e<Y_i$, and $K_eY_e<K_iY_i$, the unit-cooperativity response has its
unique maximum over positive inputs at the positive `turningInput`. It increases strictly
before the maximum and decreases strictly after it. Derived here from Cleland and Sethupathy
(2006), Eq. (2). -/
theorem unitResponse_halfHat (hKi : 0 < Ki) (hK : Ki < Ke) (hYe : 0 < Ye) (hY : Ye < Yi)
    (hprod : Ke * Ye < Ki * Yi) :
    let Astar := turningInput Ke Ki Ye Yi
    0 < Astar ∧ StrictMonoOn (unitResponse Ke Ki Ye Yi) (Ioo 0 Astar) ∧
      StrictAntiOn (unitResponse Ke Ki Ye Yi) (Ioi Astar) ∧
      ∀ A > 0, A ≠ Astar → unitResponse Ke Ki Ye Yi A < unitResponse Ke Ki Ye Yi Astar := by
  let Astar := turningInput Ke Ki Ye Yi
  let e := Real.sqrt (Ke * Ye)
  let i := Real.sqrt (Ki * Yi)
  have hKe := hKi.trans hK
  have hYi := hYe.trans hY
  have hden : 0 < i - e := sub_pos.mpr (Real.sqrt_lt_sqrt (mul_pos hKe hYe).le hprod)
  have hnum : 0 < e * Yi - i * Ye := turningNumerator_pos hKi hK hYe hY
  have hstar : 0 < Astar := div_pos hnum hden
  have hroot : Astar * (i - e) = e * Yi - i * Ye := by
    change ((e * Yi - i * Ye) / (i - e)) * (i - e) = _
    exact div_mul_cancel₀ _ hden.ne'
  have hfactor (A : ℝ) : e * (A + Yi) - i * (A + Ye) = (Astar - A) * (i - e) := by
    rw [sub_mul, hroot]
    ring
  have hcont : ContinuousOn (unitResponse Ke Ki Ye Yi) (Ioi 0) :=
    fun A hA => (hasDerivAt_unitResponse hYe hYi hA).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn (unitResponse Ke Ki Ye Yi) (Ioi 0 ∩ Iic Astar) := by
    apply strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Iic Astar))
      (hcont.mono inter_subset_left)
    intro A hm
    rw [interior_inter, interior_Ioi, interior_Iic] at hm
    apply (deriv_unitResponse_sign hKe hKi hYe hYi hm.1).1.mpr
    change 0 < e * (A + Yi) - i * (A + Ye)
    rw [hfactor]
    exact mul_pos (sub_pos.mpr hm.2) hden
  have hdec : StrictAntiOn (unitResponse Ke Ki Ye Yi) (Ici Astar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici Astar)
      (hcont.mono fun A hA => hstar.trans_le hA)
    intro A hm
    rw [interior_Ici] at hm
    apply (deriv_unitResponse_sign hKe hKi hYe hYi (hstar.trans hm)).2.mpr
    change e * (A + Yi) - i * (A + Ye) < 0
    rw [hfactor]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hm) hden
  refine ⟨hstar, hinc.mono (fun _ h => ⟨h.1, h.2.le⟩), hdec.mono (fun _ h => h.le), ?_⟩
  intro A hA hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hinc ⟨hA, h.le⟩ ⟨hstar, le_rfl⟩ h
  · exact hdec le_rfl h.le h

/-- If $K_e>K_i>0$, $0<Y_e<Y_i$, and $K_eY_e\ge K_iY_i$, the unit-cooperativity response is
strictly increasing on positive inputs, including at equality of the products, so it has no
interior maximum. Derived here from Cleland and Sethupathy (2006), Eq. (2). -/
theorem unitResponse_strictMono (hKi : 0 < Ki) (hK : Ki < Ke) (hYe : 0 < Ye) (hY : Ye < Yi)
    (hprod : Ki * Yi ≤ Ke * Ye) : StrictMonoOn (unitResponse Ke Ki Ye Yi) (Ioi 0) := by
  have hYi := hYe.trans hY
  have hKe := hKi.trans hK
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hA => (hasDerivAt_unitResponse hYe hYi hA).continuousAt.continuousWithinAt)
  intro A hA
  rw [interior_Ioi] at hA
  have hs := Real.sqrt_le_sqrt hprod
  have hn := turningNumerator_pos hKi hK hYe hY
  have hm := mul_nonneg (sub_nonneg.mpr hs) (mem_Ioi.mp hA).le
  apply (deriv_unitResponse_sign hKe hKi hYe hYi hA).1.mpr
  linarith

end Domains.Biology.Neuroscience.HalfHatResponse
