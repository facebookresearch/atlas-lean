/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRAsymptotics
public import MathlibExt.Analysis.SpecialFunctions.LambertWFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Finite-time intervention in the SIR model and the single-switch control

Susceptible and infected fractions `x, y` of a closed population follow the SIR model with
recovery rate `γ > 0`, basic reproduction number `σ₀ > 0` and a controlled reproduction number
`σ(t) ∈ [0, σ₀]` on a window `[0, T]` (Ketcheson 2021, Eqs. (1)–(3)):

  `x' = -γ σ(t) x y`,   `y' = γ σ(t) x y - γ y`,   `x(0) = x₀ > 0`, `y(0) = y₀ > 0`.

The goal is to maximize the eventual susceptible fraction `x∞`, after the control has ended and
the epidemic runs with `σ = σ₀`.

## Main definitions

* `firstIntegral σ₀ x y = x e^{-σ₀ (x + y)}`: the first integral `μ` of the uncontrolled flow.
* `finalSusceptibleOfFirstIntegral σ₀ m` and `finalSusceptible σ₀ x y`: the final susceptible
  fraction `x∞ = -(1/σ₀) W₀(-σ₀ μ)`, the root in `(0, 1/σ₀]` of `x∞ e^{-σ₀ x∞} = μ`.
* `IsAdmissibleControl σ₀ T σ`: `σ` is measurable with `σ(t) ∈ [0, σ₀]` for a.e. `t ∈ [0, T]`.
* `IsControlledSolution γ T σ x y`: `(x, y)` solves the controlled system on `[0, T]` in integral
  (Carathéodory) form.
* `switchingThreshold σ₀ γ T t = 1 / (σ₀ (1 - e^{-γ (T - t)}))` and `IsSwitchingTime`: the
  switching time `t*` of the single-switch control.
* `singleSwitchControl σ₀ τ`: the bang–bang control equal to `σ₀` before `τ` and `0` from `τ` on.
* `singleSwitchIntegral σ₀ γ T I τ = (σ₀/γ) I(τ) (1 - e^{-γ (T - τ)})`.

## Main results

* `tendsto_finalSusceptible_of_isSolution`: along the uncontrolled SIR flow from `(x₀, y₀)`,
  `x(t) → x∞(x₀, y₀)`.
* `hasDerivWithinAt_firstIntegral`, `hasDerivWithinAt_finalSusceptible`: along a controlled
  trajectory, `μ' = γ y (σ₀ - σ) μ` and `x∞' = γ y x∞ (σ₀ - σ) / (1 - σ₀ x∞)`.
* `IsControlledSolution.firstIntegral_eq_mul_exp`:
  `μ(t) = μ(0) exp(γ ∫₀ᵗ y (σ₀ - σ))` for every admissible control.
* `IsControlledSolution.finalSusceptible_le`: every admissible control weakly increases `x∞`,
  and `x∞(x₀, y₀) ≤ x∞(x(T), y(T)) < 1/σ₀`.
* `existsUnique_isSwitchingTime`: the switching time is unique; it is `0` iff
  `x₀ ≤ 1 / (σ₀ (1 - e^{-γ T}))`, and otherwise the unique `t* ∈ (0, T)` with
  `x(t*) = 1 / (σ₀ (1 - e^{-γ (T - t*)}))`.
* `IsControlledSolution.integral_singleSwitch`: under the single-switch control with switch at
  `τ`, `∫₀ᵀ y (σ₀ - σ) = (σ₀/γ) y(τ) (1 - e^{-γ (T - τ)})`.
* `hasDerivAt_singleSwitchIntegral`:
  `dI/dτ = σ₀ y(τ) [σ₀ x(τ) (1 - e^{-γ (T - τ)}) - 1]`; for `τ ∈ (0, T)` it vanishes exactly
  when `τ` is the switching time (`singleSwitchIntegral_deriv_eq_zero_iff`).
* `singleSwitchIntegral_lt_of_isSwitchingTime`, `finalSusceptible_singleSwitch_lt`: among
  single-switch controls, the switching time `t*` gives the strictly largest `I`, hence the
  strictly largest `x∞(x(T), y(T))`; `exists_isControlledSolution_singleSwitch` gives the
  single-switch trajectories.

## References

* D. I. Ketcheson, *Optimal control of an SIR epidemic through finite-time non-pharmaceutical
  intervention*, J. Math. Biol. 83 (2021), Article 7, Sections 2–3,
  doi:10.1007/s00285-021-01628-9.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

open MathlibExt.Biology.Epidemiology.SIR MetaMathlibExt

/-! ### The first integral and the final susceptible fraction -/

/-- **First integral of the SIR flow.** For a basic reproduction number `σ₀`, a susceptible
fraction `x` and an infected fraction `y`, `μ(x, y) = x e^{-σ₀ (x + y)}`. It is constant along
every solution of the uncontrolled SIR system `x' = -γ σ₀ x y`, `y' = γ σ₀ x y - γ y`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1 (the definition of `μ` before
Eq. (5)). -/
noncomputable def firstIntegral (σ₀ x y : ℝ) : ℝ :=
  x * exp (-(σ₀ * (x + y)))

/-- **Final susceptible fraction as a function of the first integral.** For `σ₀ > 0` and a real
`m` with `σ₀ m < e^{-1}`, this is `-(1/σ₀) W₀(-σ₀ m)`, where `W₀(u)` (for `u > -e^{-1}`) is the
principal real branch of the Lambert W function: the unique preimage `w > -1` of `u` under the
Lambert map `w ↦ w e^w` (`MetaMathlibExt.existsUnique_lambertMap_preimage`). If moreover
`0 ≤ m`, it is the unique root in `[0, 1/σ₀]` of `z e^{-σ₀ z} = m`, and it is `< 1/σ₀`. For
`σ₀ m ≥ e^{-1}` the value is `1/σ₀`: at the boundary `σ₀ m = e^{-1}` this is
`-(1/σ₀) W₀(-e^{-1})`, the root `z = 1/σ₀`, and beyond it a convention.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5). -/
noncomputable def finalSusceptibleOfFirstIntegral (σ₀ m : ℝ) : ℝ :=
  if h : -exp (-1) < -(σ₀ * m) then
    -(existsUnique_lambertMap_preimage _ h).exists.choose.1 / σ₀
  else 1 / σ₀

/-- **Final susceptible fraction from a state.** For a basic reproduction number `σ₀ > 0`,
`x∞(x, y) = -(1/σ₀) W₀(-σ₀ μ(x, y))` with `μ(x, y) = x e^{-σ₀ (x + y)}` (`firstIntegral`) and
`W₀` the principal real branch of the Lambert W function. For `x > 0`, `y > 0` it is the unique
root in `(0, 1/σ₀)` of `x∞ e^{-σ₀ x∞} = μ(x, y)` (`finalSusceptible_spec`,
`eq_finalSusceptible`), and the uncontrolled SIR flow from `(x, y)` has `x(t) → x∞(x, y)`
(`tendsto_finalSusceptible_of_isSolution`). The conventions of `finalSusceptibleOfFirstIntegral`
apply outside this range.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5). -/
noncomputable def finalSusceptible (σ₀ x y : ℝ) : ℝ :=
  finalSusceptibleOfFirstIntegral σ₀ (firstIntegral σ₀ x y)

/-- `z ↦ z e^{-σ₀ z}` has derivative `e^{-σ₀ z} (1 - σ₀ z)`. -/
private theorem hasDerivAt_finalSizeMap (σ₀ z : ℝ) :
    HasDerivAt (fun z => z * exp (-(σ₀ * z))) (exp (-(σ₀ * z)) * (1 - σ₀ * z)) z := by
  have h := (hasDerivAt_id' z).fun_mul (((hasDerivAt_id' z).const_mul σ₀).fun_neg.exp)
  convert h using 1
  ring

/-- `z ↦ z e^{-σ₀ z}` is strictly increasing on `[0, 1/σ₀]`. -/
private theorem finalSizeMap_strictMonoOn {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    StrictMonoOn (fun z => z * exp (-(σ₀ * z))) (Icc 0 (1 / σ₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (hasDerivAt_finalSizeMap σ₀ z).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_finalSizeMap σ₀ z).deriv]
  have h1 : z * σ₀ < 1 := (lt_div_iff₀ hσ₀).1 hz.2
  exact mul_pos (exp_pos _) (by linarith)

private theorem finalSizeMap_inv {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    1 / σ₀ * exp (-(σ₀ * (1 / σ₀))) = exp (-1) / σ₀ := by
  rw [mul_one_div_cancel hσ₀.ne']
  ring

/-- **Defining property of the final susceptible fraction.** For `σ₀ > 0` and `0 ≤ m` with
`σ₀ m ≤ e^{-1}`, the value `z = finalSusceptibleOfFirstIntegral σ₀ m` lies in `[0, 1/σ₀]` and
solves `z e^{-σ₀ z} = m`. -/
theorem finalSusceptibleOfFirstIntegral_spec {σ₀ m : ℝ} (hσ₀ : 0 < σ₀) (hm : 0 ≤ m)
    (hm' : σ₀ * m ≤ exp (-1)) :
    finalSusceptibleOfFirstIntegral σ₀ m ∈ Icc 0 (1 / σ₀) ∧
      finalSusceptibleOfFirstIntegral σ₀ m *
        exp (-(σ₀ * finalSusceptibleOfFirstIntegral σ₀ m)) = m := by
  unfold finalSusceptibleOfFirstIntegral
  split_ifs with h
  · set w := (existsUnique_lambertMap_preimage _ h).exists.choose
    have hw : lambertMap w.1 = -(σ₀ * m) :=
      (existsUnique_lambertMap_preimage _ h).exists.choose_spec
    rw [lambertMap_apply] at hw
    have hw1 : -1 < w.1 := w.2
    have hw0 : w.1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := mul_pos hpos (exp_pos w.1)
      nlinarith
    refine ⟨⟨div_nonneg (by linarith) hσ₀.le,
      div_le_div_of_nonneg_right (by linarith) hσ₀.le⟩, ?_⟩
    rw [show -(σ₀ * (-w.1 / σ₀)) = w.1 by field_simp]
    field_simp
    linarith
  · have heq : σ₀ * m = exp (-1) := le_antisymm hm' (by push Not at h; linarith)
    refine ⟨⟨by positivity, le_rfl⟩, ?_⟩
    rw [finalSizeMap_inv hσ₀, ← heq]
    field_simp

/-- **The final susceptible fraction lies below `1/σ₀`.** For `σ₀ > 0` and `σ₀ m < e^{-1}`,
`finalSusceptibleOfFirstIntegral σ₀ m < 1/σ₀`. -/
theorem finalSusceptibleOfFirstIntegral_lt {σ₀ m : ℝ} (hσ₀ : 0 < σ₀) (hm : σ₀ * m < exp (-1)) :
    finalSusceptibleOfFirstIntegral σ₀ m < 1 / σ₀ := by
  have h : -exp (-1) < -(σ₀ * m) := by linarith
  unfold finalSusceptibleOfFirstIntegral
  rw [dite_eq_left h]
  exact div_lt_div_of_pos_right
    (by linarith [(existsUnique_lambertMap_preimage _ h).exists.choose.2]) hσ₀

/-- **Positivity of the final susceptible fraction.** For `σ₀ > 0`, `0 < m` and `σ₀ m ≤ e^{-1}`,
`finalSusceptibleOfFirstIntegral σ₀ m > 0`. -/
theorem finalSusceptibleOfFirstIntegral_pos {σ₀ m : ℝ} (hσ₀ : 0 < σ₀) (hm : 0 < m)
    (hm' : σ₀ * m ≤ exp (-1)) : 0 < finalSusceptibleOfFirstIntegral σ₀ m := by
  obtain ⟨⟨h0, -⟩, h⟩ := finalSusceptibleOfFirstIntegral_spec hσ₀ hm.le hm'
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at h
    exact absurd h hm.ne
  · exact h0

/-- **Lambert W form of the final susceptible fraction.** For `σ₀ > 0` and `σ₀ m < e^{-1}`,
`w = -σ₀ z` with `z = finalSusceptibleOfFirstIntegral σ₀ m` satisfies `w > -1` and
`w e^w = -σ₀ m`, so `w = W₀(-σ₀ m)` is the principal-branch preimage of
`MetaMathlibExt.existsUnique_lambertMap_preimage` and `z = -(1/σ₀) W₀(-σ₀ m)`. -/
theorem lambertMap_neg_mul_finalSusceptibleOfFirstIntegral {σ₀ m : ℝ} (hσ₀ : 0 < σ₀)
    (hm : σ₀ * m < exp (-1)) :
    -1 < -(σ₀ * finalSusceptibleOfFirstIntegral σ₀ m) ∧
      lambertMap (-(σ₀ * finalSusceptibleOfFirstIntegral σ₀ m)) = -(σ₀ * m) := by
  have h : -exp (-1) < -(σ₀ * m) := by linarith
  unfold finalSusceptibleOfFirstIntegral
  rw [dite_eq_left h, show -(σ₀ * (-(existsUnique_lambertMap_preimage _ h).exists.choose.1 / σ₀)) =
    (existsUnique_lambertMap_preimage _ h).exists.choose.1 by field_simp]
  exact ⟨(existsUnique_lambertMap_preimage _ h).exists.choose.2,
    (existsUnique_lambertMap_preimage _ h).exists.choose_spec⟩

/-- **Uniqueness of the final susceptible fraction.** For `σ₀ > 0`, every `z ∈ [0, 1/σ₀]` is
the final susceptible fraction of its own first-integral value:
`finalSusceptibleOfFirstIntegral σ₀ (z e^{-σ₀ z}) = z`. So `z e^{-σ₀ z} = m` has no root in
`[0, 1/σ₀]` other than `finalSusceptibleOfFirstIntegral σ₀ m`. -/
theorem finalSusceptibleOfFirstIntegral_mul_exp {σ₀ z : ℝ} (hσ₀ : 0 < σ₀)
    (hz : z ∈ Icc 0 (1 / σ₀)) :
    finalSusceptibleOfFirstIntegral σ₀ (z * exp (-(σ₀ * z))) = z := by
  have hmono := finalSizeMap_strictMonoOn hσ₀
  have hm0 : 0 ≤ z * exp (-(σ₀ * z)) := mul_nonneg hz.1 (exp_pos _).le
  have hm1 : σ₀ * (z * exp (-(σ₀ * z))) ≤ exp (-1) := by
    have := hmono.monotoneOn hz ⟨by positivity, le_rfl⟩ hz.2
    rw [finalSizeMap_inv hσ₀] at this
    rw [le_div_iff₀ hσ₀] at this
    linarith
  obtain ⟨hmem, heq⟩ := finalSusceptibleOfFirstIntegral_spec hσ₀ hm0 hm1
  exact hmono.injOn hmem hz heq

/-- **Monotonicity in the first integral.** For `σ₀ > 0`, `m ↦ finalSusceptibleOfFirstIntegral σ₀ m`
is strictly increasing on `[0, e^{-1}/σ₀]`. -/
theorem finalSusceptibleOfFirstIntegral_strictMonoOn {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    StrictMonoOn (finalSusceptibleOfFirstIntegral σ₀) (Icc 0 (exp (-1) / σ₀)) := by
  intro m₁ hm₁ m₂ hm₂ h12
  have hb : ∀ {m}, m ∈ Icc 0 (exp (-1) / σ₀) → σ₀ * m ≤ exp (-1) := fun hm => by
    have := (le_div_iff₀ hσ₀).1 hm.2
    linarith
  obtain ⟨hz₁, he₁⟩ := finalSusceptibleOfFirstIntegral_spec hσ₀ hm₁.1 (hb hm₁)
  obtain ⟨hz₂, he₂⟩ := finalSusceptibleOfFirstIntegral_spec hσ₀ hm₂.1 (hb hm₂)
  by_contra hle
  push Not at hle
  have := (finalSizeMap_strictMonoOn hσ₀).monotoneOn hz₂ hz₁ hle
  linarith

/-- **Derivative of the final susceptible fraction in the first integral.** For `σ₀ > 0`,
`0 < m` and `σ₀ m < e^{-1}`, with `z = finalSusceptibleOfFirstIntegral σ₀ m`,
`dz/dm = e^{σ₀ z} / (1 - σ₀ z)`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (7c). -/
theorem hasDerivAt_finalSusceptibleOfFirstIntegral {σ₀ m : ℝ} (hσ₀ : 0 < σ₀) (hm : 0 < m)
    (hm' : σ₀ * m < exp (-1)) :
    HasDerivAt (finalSusceptibleOfFirstIntegral σ₀)
      (exp (σ₀ * finalSusceptibleOfFirstIntegral σ₀ m) /
        (1 - σ₀ * finalSusceptibleOfFirstIntegral σ₀ m)) m := by
  set F := finalSusceptibleOfFirstIntegral σ₀ with hF
  have hz1 : F m < 1 / σ₀ := finalSusceptibleOfFirstIntegral_lt hσ₀ hm'
  have hz1' : σ₀ * F m < 1 := by
    have := (lt_div_iff₀ hσ₀).1 hz1
    linarith
  set s := Ioo (0 : ℝ) (exp (-1) / σ₀) with hs
  have hms : m ∈ s := ⟨hm, (lt_div_iff₀ hσ₀).2 (by linarith)⟩
  have hsn : s ∈ 𝓝 m := Ioo_mem_nhds hms.1 hms.2
  have hspec : ∀ m' ∈ s, F m' ∈ Icc 0 (1 / σ₀) ∧ F m' * exp (-(σ₀ * F m')) = m' :=
    fun m' hm' => finalSusceptibleOfFirstIntegral_spec hσ₀ hm'.1.le
      (by have := (lt_div_iff₀ hσ₀).1 hm'.2; linarith)
  have hcont : ContinuousAt F m := by
    refine ((finalSusceptibleOfFirstIntegral_strictMonoOn hσ₀).mono Ioo_subset_Icc_self
      |>.continuousAt_of_image_mem_nhds hsn ?_)
    have hz0 : 0 < F m := finalSusceptibleOfFirstIntegral_pos hσ₀ hm hm'.le
    refine mem_of_superset (Ioo_mem_nhds hz0 hz1) fun z hz => ?_
    refine ⟨z * exp (-(σ₀ * z)), ⟨mul_pos hz.1 (exp_pos _), ?_⟩,
      finalSusceptibleOfFirstIntegral_mul_exp hσ₀ (Ioo_subset_Icc_self hz)⟩
    have := (finalSizeMap_strictMonoOn hσ₀) (Ioo_subset_Icc_self hz)
      ⟨by positivity, le_rfl⟩ hz.2
    simp only at this
    rwa [finalSizeMap_inv hσ₀] at this
  have hne : exp (-(σ₀ * F m)) * (1 - σ₀ * F m) ≠ 0 :=
    mul_ne_zero (exp_pos _).ne' (by linarith)
  have hev : ∀ᶠ m' in 𝓝 m, (fun z => z * exp (-(σ₀ * z))) (F m') = m' := by
    filter_upwards [hsn] with m' hm'
    exact (hspec m' hm').2
  have := HasDerivAt.of_local_left_inverse hcont (hasDerivAt_finalSizeMap σ₀ (F m)) hne hev
  convert this using 1
  rw [mul_inv, exp_neg, inv_inv, div_eq_mul_inv]

/-- **The first integral is positive.** For `x > 0`, `firstIntegral σ₀ x y > 0`. -/
theorem firstIntegral_pos {σ₀ x : ℝ} (y : ℝ) (hx : 0 < x) : 0 < firstIntegral σ₀ x y :=
  mul_pos hx (exp_pos _)

/-- **Bound on the first integral.** For `σ₀ > 0`, any real `x` and `y > 0`,
`σ₀ μ(x, y) < e^{-1}`: `u e^{-u} ≤ e^{-1}` for `u = σ₀ x`, and `e^{-σ₀ y} < 1`. -/
theorem mul_firstIntegral_lt {σ₀ x y : ℝ} (hσ₀ : 0 < σ₀) (hy : 0 < y) :
    σ₀ * firstIntegral σ₀ x y < exp (-1) := by
  have hu : σ₀ * x * exp (-(σ₀ * x)) ≤ exp (-1) := by
    have h1 := add_one_le_exp (σ₀ * x - 1)
    have h2 : σ₀ * x * exp (-(σ₀ * x)) ≤ exp (σ₀ * x - 1) * exp (-(σ₀ * x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    rwa [← exp_add, show σ₀ * x - 1 + -(σ₀ * x) = -1 by ring] at h2
  have hy1 : exp (-(σ₀ * y)) < 1 := exp_lt_one_iff.2 (by nlinarith)
  have hsplit : σ₀ * firstIntegral σ₀ x y = σ₀ * x * exp (-(σ₀ * x)) * exp (-(σ₀ * y)) := by
    unfold firstIntegral
    rw [mul_assoc (σ₀ * x), ← exp_add]
    ring_nf
  rw [hsplit]
  rcases le_or_gt (σ₀ * x * exp (-(σ₀ * x))) 0 with h | h
  · have := mul_nonpos_of_nonpos_of_nonneg h (exp_pos (-(σ₀ * y))).le
    linarith [exp_pos (-1)]
  · calc σ₀ * x * exp (-(σ₀ * x)) * exp (-(σ₀ * y)) < σ₀ * x * exp (-(σ₀ * x)) * 1 :=
          mul_lt_mul_of_pos_left hy1 h
      _ ≤ exp (-1) := by rwa [mul_one]

/-- **The final susceptible fraction of a state solves the final-size equation.** For `σ₀ > 0`,
`x > 0` and `y > 0`,
`x∞ = finalSusceptible σ₀ x y` satisfies `0 < x∞ < 1/σ₀` and `x∞ e^{-σ₀ x∞} = μ(x, y)`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5). -/
theorem finalSusceptible_spec {σ₀ x y : ℝ} (hσ₀ : 0 < σ₀) (hx : 0 < x) (hy : 0 < y) :
    0 < finalSusceptible σ₀ x y ∧ finalSusceptible σ₀ x y < 1 / σ₀ ∧
      finalSusceptible σ₀ x y * exp (-(σ₀ * finalSusceptible σ₀ x y)) =
        firstIntegral σ₀ x y := by
  have hm := firstIntegral_pos y (σ₀ := σ₀) hx
  have hm' := mul_firstIntegral_lt (x := x) hσ₀ hy
  exact ⟨finalSusceptibleOfFirstIntegral_pos hσ₀ hm hm'.le,
    finalSusceptibleOfFirstIntegral_lt hσ₀ hm',
    (finalSusceptibleOfFirstIntegral_spec hσ₀ hm.le hm'.le).2⟩

/-- **Uniqueness of the final susceptible fraction of a state.** For `σ₀ > 0`, if
`z ∈ [0, 1/σ₀]` solves `z e^{-σ₀ z} = μ(x, y)`, then `z = x∞(x, y)`. -/
theorem eq_finalSusceptible {σ₀ x y z : ℝ} (hσ₀ : 0 < σ₀) (hz : z ∈ Icc 0 (1 / σ₀))
    (h : z * exp (-(σ₀ * z)) = firstIntegral σ₀ x y) : z = finalSusceptible σ₀ x y := by
  rw [finalSusceptible, ← h, finalSusceptibleOfFirstIntegral_mul_exp hσ₀ hz]

/-- **Lambert W form of the final susceptible fraction of a state.** For `σ₀ > 0`, `x > 0` and
`y > 0`, `w = -σ₀ x∞(x, y)` satisfies `w > -1` and `w e^w = -σ₀ μ(x, y)`; that is,
`x∞(x, y) = -(1/σ₀) W₀(-σ₀ μ(x, y))` with `W₀` the principal real branch of the Lambert W
function (`MetaMathlibExt.existsUnique_lambertMap_preimage`).

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5). -/
theorem lambertMap_neg_mul_finalSusceptible {σ₀ x y : ℝ} (hσ₀ : 0 < σ₀) (hy : 0 < y) :
    -1 < -(σ₀ * finalSusceptible σ₀ x y) ∧
      lambertMap (-(σ₀ * finalSusceptible σ₀ x y)) = -(σ₀ * firstIntegral σ₀ x y) :=
  lambertMap_neg_mul_finalSusceptibleOfFirstIntegral hσ₀ (mul_firstIntegral_lt hσ₀ hy)

/-- **`x∞` increases with the first integral.** For `σ₀ > 0` and states `(x, y)`, `(x', y')`
with positive coordinates, `x∞(x, y) ≤ x∞(x', y')` iff `μ(x, y) ≤ μ(x', y')`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3 ("`x∞` is a strictly
monotone increasing function of `μ`"). -/
theorem finalSusceptible_le_finalSusceptible_iff {σ₀ x y x' y' : ℝ} (hσ₀ : 0 < σ₀) (hx : 0 < x)
    (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    finalSusceptible σ₀ x y ≤ finalSusceptible σ₀ x' y' ↔
      firstIntegral σ₀ x y ≤ firstIntegral σ₀ x' y' := by
  have hmem : ∀ {a b : ℝ}, 0 < a → 0 < b → firstIntegral σ₀ a b ∈ Icc 0 (exp (-1) / σ₀) :=
    fun {a b} ha hb => ⟨(firstIntegral_pos _ ha).le,
      (le_div_iff₀ hσ₀).2 (by linarith [mul_firstIntegral_lt (x := a) hσ₀ hb])⟩
  exact (finalSusceptibleOfFirstIntegral_strictMonoOn hσ₀).le_iff_le (hmem hx hy) (hmem hx' hy')

/-- **`x∞` strictly increases with the first integral.** For `σ₀ > 0` and states `(x, y)`,
`(x', y')` with positive coordinates, `x∞(x, y) < x∞(x', y')` iff `μ(x, y) < μ(x', y')`. -/
theorem finalSusceptible_lt_finalSusceptible_iff {σ₀ x y x' y' : ℝ} (hσ₀ : 0 < σ₀) (hx : 0 < x)
    (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    finalSusceptible σ₀ x y < finalSusceptible σ₀ x' y' ↔
      firstIntegral σ₀ x y < firstIntegral σ₀ x' y' := by
  rw [← not_le, ← not_le, finalSusceptible_le_finalSusceptible_iff hσ₀ hx' hy' hx hy]

/-! ### The uncontrolled flow and the final size -/

/-- **The uncontrolled SIR flow tends to the final susceptible fraction.** Let `(S, I, R)` solve
the Kermack–McKendrick system with transmission rate `γ σ₀`, removal rate `γ > 0` and
population size `1`, i.e. `S' = -γ σ₀ S I`, `I' = γ σ₀ S I - γ I`, `R' = γ I` for `t ≥ 0`
(`IsSolution (γ * σ₀) γ 1 S I R`), with `σ₀ > 0`, `S(0) > 0`, `I(0) > 0` and `R(0) ≥ 0`. Then
`S(t) → x∞(S(0), I(0))` as `t → ∞`: the limit of `IsSolution.tendsto_final_size` is the root in
`(0, 1/σ₀)` of `z e^{-σ₀ z} = S(0) e^{-σ₀ (S(0) + I(0))}`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, the derivation of Eq. (5). -/
theorem tendsto_finalSusceptible_of_isSolution {γ σ₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hS : 0 < S 0)
    (hI : 0 < I 0) (hR : 0 ≤ R 0) :
    Tendsto S atTop (𝓝 (finalSusceptible σ₀ (S 0) (I 0))) := by
  obtain ⟨Sinf, -, hSl, -, -, -, hle, -, hfs⟩ :=
    h.tendsto_final_size (by positivity) hγ zero_le_one hS.le hI.le hR
  have hβ : γ * σ₀ / γ = σ₀ := by field_simp
  obtain ⟨hz0, hz1, hzeq⟩ := finalSusceptible_spec hσ₀ hS hI
  set z := finalSusceptible σ₀ (S 0) (I 0) with hz
  have hzS : z ≤ S 0 := by
    rcases le_or_gt (S 0) (1 / σ₀) with hS1 | hS1
    · by_contra hlt
      push Not at hlt
      have hmono := (finalSizeMap_strictMonoOn hσ₀).monotoneOn ⟨hS.le, hS1⟩ ⟨hz0.le, hz1.le⟩
        hlt.le
      simp only [hzeq, firstIntegral] at hmono
      have hexp : exp (-(σ₀ * (S 0 + I 0))) < exp (-(σ₀ * S 0)) :=
        exp_lt_exp.2 (by nlinarith)
      linarith [mul_lt_mul_of_pos_left hexp hS]
    · linarith
  have hzfs : z = S 0 * exp (-(γ * σ₀ / γ * (S 0 + I 0 - z) / 1)) := by
    rw [hβ, div_one]
    have : S 0 * exp (-(σ₀ * (S 0 + I 0 - z))) = z * exp (-(σ₀ * z)) * exp (σ₀ * z) := by
      rw [hzeq, firstIntegral, mul_assoc, ← exp_add]
      ring_nf
    rw [this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hSz : Sinf = z := final_size_root_unique (by positivity) hγ one_pos hS.le hI hle hzS hfs hzfs
  rwa [hSz] at hSl

/-! ### Rates of change along a controlled trajectory -/

/-- **Rate of change of the first integral under control.** Let `x, y` be differentiable at `t`
(within a set `u`) with the controlled SIR derivatives for the control value `s = σ(t)`:
`x'(t) = -γ s x(t) y(t)` and `y'(t) = γ s x(t) y(t) - γ y(t)`. Then the first integral
`μ(x, y) = x e^{-σ₀ (x + y)}` has derivative `μ' = γ y(t) (σ₀ - s) μ(x(t), y(t))` at `t`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3 (the computation
of `μ'`). -/
theorem hasDerivWithinAt_firstIntegral {σ₀ γ s t : ℝ} {x y : ℝ → ℝ} {u : Set ℝ}
    (hx : HasDerivWithinAt x (-(γ * s * x t * y t)) u t)
    (hy : HasDerivWithinAt y (γ * s * x t * y t - γ * y t) u t) :
    HasDerivWithinAt (fun τ => firstIntegral σ₀ (x τ) (y τ))
      (γ * y t * (σ₀ - s) * firstIntegral σ₀ (x t) (y t)) u t := by
  unfold firstIntegral
  have := hx.fun_mul (((hx.fun_add hy).const_mul σ₀).fun_neg.exp)
  convert this using 1
  ring

/-- **The first integral never decreases under an admissible control value.** Under the
hypotheses of `hasDerivWithinAt_firstIntegral`, with `x(t) ≥ 0`, `y(t) ≥ 0` and `s ≤ σ₀`, the
derivative `γ y(t) (σ₀ - s) μ(x(t), y(t))` of the first integral is nonnegative (for `γ ≥ 0`). -/
theorem firstIntegral_deriv_nonneg {σ₀ γ s x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : s ≤ σ₀) : 0 ≤ γ * y * (σ₀ - s) * firstIntegral σ₀ x y :=
  mul_nonneg (mul_nonneg (mul_nonneg hγ hy) (sub_nonneg.2 hs))
    (mul_nonneg hx (exp_pos _).le)

/-- **Rate of change of the final susceptible fraction under control.** Let `σ₀ > 0` and let
`x, y` be differentiable at `t` (within a set `u`) with the controlled SIR derivatives for the
control value `s = σ(t)`: `x'(t) = -γ s x(t) y(t)`, `y'(t) = γ s x(t) y(t) - γ y(t)`, where
`x(t) > 0` and `y(t) > 0`. Then `τ ↦ x∞(x(τ), y(τ))` has derivative
`γ y(t) x∞ (σ₀ - s) / (1 - σ₀ x∞)` at `t`, with `x∞ = x∞(x(t), y(t)) < 1/σ₀`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (8). -/
theorem hasDerivWithinAt_finalSusceptible {σ₀ γ s t : ℝ} {x y : ℝ → ℝ} {u : Set ℝ}
    (hσ₀ : 0 < σ₀) (hxt : 0 < x t) (hyt : 0 < y t)
    (hx : HasDerivWithinAt x (-(γ * s * x t * y t)) u t)
    (hy : HasDerivWithinAt y (γ * s * x t * y t - γ * y t) u t) :
    HasDerivWithinAt (fun τ => finalSusceptible σ₀ (x τ) (y τ))
      (γ * y t * finalSusceptible σ₀ (x t) (y t) /
        (1 - σ₀ * finalSusceptible σ₀ (x t) (y t)) * (σ₀ - s)) u t := by
  have hm := firstIntegral_pos (σ₀ := σ₀) (y t) hxt
  have hm' := mul_firstIntegral_lt (x := x t) hσ₀ hyt
  have hF := (hasDerivAt_finalSusceptibleOfFirstIntegral hσ₀ hm hm').comp_hasDerivWithinAt t
    (hasDerivWithinAt_firstIntegral (σ₀ := σ₀) hx hy)
  obtain ⟨-, -, hzeq⟩ := finalSusceptible_spec hσ₀ hxt hyt
  rw [finalSusceptible] at hzeq
  set z := finalSusceptibleOfFirstIntegral σ₀ (firstIntegral σ₀ (x t) (y t)) with hz
  change HasDerivWithinAt (finalSusceptibleOfFirstIntegral σ₀ ∘
    fun τ => firstIntegral σ₀ (x τ) (y τ)) (γ * y t * z / (1 - σ₀ * z) * (σ₀ - s)) u t
  refine hF.congr_deriv ?_
  rw [← hzeq]
  have he : exp (σ₀ * z) * exp (-(σ₀ * z)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc exp (σ₀ * z) / (1 - σ₀ * z) * (γ * y t * (σ₀ - s) * (z * exp (-(σ₀ * z))))
      = exp (σ₀ * z) * exp (-(σ₀ * z)) * (γ * y t * z * (σ₀ - s)) / (1 - σ₀ * z) := by ring
    _ = γ * y t * z / (1 - σ₀ * z) * (σ₀ - s) := by rw [he, one_mul]; ring

/-- **The final susceptible fraction never decreases under an admissible control value.** For
`σ₀ > 0`, `γ ≥ 0`, `y > 0`, `0 < x∞ < 1/σ₀` and `s ≤ σ₀`, the rate
`γ y x∞ (σ₀ - s) / (1 - σ₀ x∞)` of `hasDerivWithinAt_finalSusceptible` is nonnegative. -/
theorem finalSusceptible_deriv_nonneg {σ₀ γ s y z : ℝ} (hσ₀ : 0 < σ₀) (hγ : 0 ≤ γ)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z < 1 / σ₀) (hs : s ≤ σ₀) :
    0 ≤ γ * y * z / (1 - σ₀ * z) * (σ₀ - s) := by
  have : σ₀ * z < 1 := by
    have := (lt_div_iff₀ hσ₀).1 hz1
    linarith
  exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (by linarith)

/-! ### Admissible controls and controlled trajectories -/

/-- **Admissible control.** A control on the window `[0, T]` with basic reproduction number `σ₀`
is a measurable function `σ : ℝ → ℝ` with `0 ≤ σ(t) ≤ σ₀` for almost every `t ∈ [0, T]`; its
values outside `[0, T]` play no role.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.2 (definition of an admissible
control). -/
structure IsAdmissibleControl (σ₀ T : ℝ) (σ : ℝ → ℝ) : Prop where
  /-- The control is measurable. -/
  measurable : Measurable σ
  /-- `0 ≤ σ(t) ≤ σ₀` for almost every `t ∈ [0, T]`. -/
  ae_mem_Icc : ∀ᵐ t, t ∈ Icc 0 T → σ t ∈ Icc 0 σ₀

/-- **Controlled SIR trajectory.** `(x, y)` solves the controlled SIR system
`x' = -γ σ(t) x y`, `y' = γ σ(t) x y - γ y` on `[0, T]` in integral (Carathéodory) form: `x` and
`y` are continuous on `[0, T]` and, for every `t ∈ [0, T]`,
`x(t) = x(0) - ∫₀ᵗ γ σ x y` and `y(t) = y(0) + ∫₀ᵗ (γ σ x y - γ y)`; for an admissible control
the integrands are integrable on `[0, T]` (`IsAdmissibleControl.intervalIntegrable`). Values
outside `[0, T]` play no role.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 1, Eq. (2). -/
structure IsControlledSolution (γ T : ℝ) (σ x y : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[0, T]`. -/
  continuousOn_susceptible : ContinuousOn x (Icc 0 T)
  /-- The infected fraction is continuous on `[0, T]`. -/
  continuousOn_infected : ContinuousOn y (Icc 0 T)
  /-- Susceptibles are infected at rate `γ σ x y`. -/
  susceptible_eq : ∀ t ∈ Icc 0 T, x t = x 0 - ∫ s in (0 : ℝ)..t, γ * σ s * x s * y s
  /-- Infected individuals gain new infections and recover at rate `γ`. -/
  infected_eq : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, (γ * σ s * x s * y s - γ * y s)

/-- **Admissible controls are integrable.** For `T ≥ 0`, an admissible control on `[0, T]` is
interval integrable on `[0, T]`. -/
theorem IsAdmissibleControl.intervalIntegrable {σ₀ T : ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) : IntervalIntegrable σ volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine Measure.integrableOn_of_bounded (M := σ₀) measure_Ioc_lt_top.ne
    hσ.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hσ.ae_mem_Icc] with t ht ht'
  have := ht (Ioc_subset_Icc_self ht')
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

private theorem intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc le_rfl hbc)

/-- **Integrating factor in integral form.** If `u` is continuous on `[0, T]`, `g` is integrable
on `[0, T]` and `u(t) = u(0) + ∫₀ᵗ g u` for `t ∈ [0, T]`, then `u(t) = u(0) e^{∫₀ᵗ g}` there.
The proof shows that `u e^{-∫₀ᵗ g}` is absolutely continuous with derivative `0` almost
everywhere. -/
private theorem eq_mul_exp_integral_of_integral_eq {u g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hg : IntervalIntegrable g volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, g s * u s) :
    ∀ t ∈ Icc 0 T, u t = u 0 * exp (∫ s in (0 : ℝ)..t, g s) := by
  have hI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hgu : IntervalIntegrable (fun s => g s * u s) volume 0 T :=
    hg.mul_continuousOn (hI ▸ hu)
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hA
  have hAac : AbsolutelyContinuousOnInterval A 0 T :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have huac : AbsolutelyContinuousOnInterval u 0 T := by
    have h1 := (contDiffOn_const (c := u 0) (s := uIcc (0 : ℝ) T)
      |>.absolutelyContinuousOnInterval).add
      (hgu.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
    refine h1.congr fun t ht => ?_
    simp only [Pi.add_apply]
    exact (heq t (hI ▸ ht)).symm
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hAac.continuousOn
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval (exp ∘ (-A)) 0 T := by
    refine hK.comp_absolutelyContinuousOnInterval (fun t ht => ?_) hAac.neg
    have := hC t ht
    rw [Real.norm_eq_abs, abs_le] at this
    exact ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩
  have hP := huac.mul hE
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have hae : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (u * (exp ∘ (-A))) 0 t := by
    filter_upwards [hg.ae_hasDerivAt_integral, hgu.ae_hasDerivAt_integral, h0, hT']
      with t h1 h2 h3 h4 ht
    rw [hI] at ht
    have htIoo : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm h3), lt_of_le_of_ne ht.2 h4⟩
    have hA' : HasDerivAt A (g t) t := h1 (hI ▸ ht) 0 left_mem_uIcc
    have hu' : HasDerivAt u (g t * u t) t := by
      refine ((h2 (hI ▸ ht) 0 left_mem_uIcc).const_add (u 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      exact heq s (Ioo_subset_Icc_self hs)
    change HasDerivAt (fun s => u s * exp (-A s)) 0 t
    convert hu'.fun_mul hA'.fun_neg.exp using 1
    ring
  obtain ⟨D, hD⟩ := hP.const_of_ae_hasDerivAt_zero hae
  intro t ht
  have h1 := hD t (hI ▸ ht)
  have h2 := hD 0 left_mem_uIcc
  simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply] at h1 h2
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  rw [hA0, neg_zero, exp_zero, mul_one] at h2
  have : u t = u t * exp (-A t) * exp (A t) := by
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [this, h1, ← h2]

namespace IsControlledSolution

variable {σ₀ γ T : ℝ} {σ x y : ℝ → ℝ}

/-- **Susceptibles, integrating-factor form.** Along a controlled trajectory with an admissible
control (`T ≥ 0`), `x(t) = x(0) e^{-∫₀ᵗ γ σ y}` for `t ∈ [0, T]`. -/
theorem susceptible_eq_mul_exp (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = x 0 * exp (-∫ s in (0 : ℝ)..t, γ * σ s * y s) := by
  have hI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hg : IntervalIntegrable (fun s => -(γ * σ s * y s)) volume 0 T :=
    ((hσ.intervalIntegrable hT).const_mul γ |>.mul_continuousOn
      (hI ▸ h.continuousOn_infected)).neg
  have := eq_mul_exp_integral_of_integral_eq hT h.continuousOn_susceptible hg (fun t ht => by
    rw [h.susceptible_eq t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => by ring) t ht
  rwa [intervalIntegral.integral_neg] at this

/-- **Infected, integrating-factor form.** Along a controlled trajectory with an admissible
control (`T ≥ 0`), `y(t) = y(0) e^{∫₀ᵗ (γ σ x - γ)}` for `t ∈ [0, T]`. -/
theorem infected_eq_mul_exp (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = y 0 * exp (∫ s in (0 : ℝ)..t, (γ * σ s * x s - γ)) := by
  have hI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hg : IntervalIntegrable (fun s => γ * σ s * x s - γ) volume 0 T :=
    ((hσ.intervalIntegrable hT).const_mul γ |>.mul_continuousOn
      (hI ▸ h.continuousOn_susceptible)).sub intervalIntegrable_const
  exact eq_mul_exp_integral_of_integral_eq hT h.continuousOn_infected hg (fun t ht => by
    rw [h.infected_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => by ring) t ht

/-- **Positivity of susceptibles.** Along a controlled trajectory with an admissible control
(`T ≥ 0`) and `x(0) > 0`, `x(t) > 0` for `t ∈ [0, T]`. -/
theorem susceptible_pos (h : IsControlledSolution γ T σ x y) (hσ : IsAdmissibleControl σ₀ T σ)
    (hT : 0 ≤ T) (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < x t := by
  rw [h.susceptible_eq_mul_exp hσ hT ht]
  positivity

/-- **Positivity of infected.** Along a controlled trajectory with an admissible control
(`T ≥ 0`) and `y(0) > 0`, `y(t) > 0` for `t ∈ [0, T]`. -/
theorem infected_pos (h : IsControlledSolution γ T σ x y) (hσ : IsAdmissibleControl σ₀ T σ)
    (hT : 0 ≤ T) (hy : 0 < y 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < y t := by
  rw [h.infected_eq_mul_exp hσ hT ht]
  positivity

/-- **Total infected-or-susceptible fraction.** Along a controlled trajectory with an
admissible control (`T ≥ 0`), `x(t) + y(t) = x(0) + y(0) - γ ∫₀ᵗ y` for `t ∈ [0, T]`. -/
theorem add_eq (h : IsControlledSolution γ T σ x y) (hσ : IsAdmissibleControl σ₀ T σ)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t + y t = x 0 + y 0 - γ * ∫ s in (0 : ℝ)..t, y s := by
  have hI : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hσi := intervalIntegrable_mono_Icc (hσ.intervalIntegrable hT) ht.1 ht.2
  have hA : IntervalIntegrable (fun s => γ * σ s * x s * y s) volume 0 t :=
    ((hσi.const_mul γ).mul_continuousOn (h.continuousOn_susceptible.mono hI)).mul_continuousOn
      (h.continuousOn_infected.mono hI)
  have hB : IntervalIntegrable (fun s => γ * y s) volume 0 t :=
    ((h.continuousOn_infected.mono hI).intervalIntegrable).const_mul γ
  rw [h.susceptible_eq t ht, h.infected_eq t ht, intervalIntegral.integral_sub hA hB,
    intervalIntegral.integral_const_mul]
  ring

/-- **Evolution of the first integral under control.** Along a controlled trajectory with an
admissible control (`T ≥ 0`), for `t ∈ [0, T]`,
`μ(x(t), y(t)) = μ(x(0), y(0)) exp(γ ∫₀ᵗ y (σ₀ - σ))`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3. -/
theorem firstIntegral_eq_mul_exp (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    firstIntegral σ₀ (x t) (y t) =
      firstIntegral σ₀ (x 0) (y 0) * exp (γ * ∫ s in (0 : ℝ)..t, y s * (σ₀ - σ s)) := by
  have hI : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hσi := intervalIntegrable_mono_Icc (hσ.intervalIntegrable hT) ht.1 ht.2
  have hσy : IntervalIntegrable (fun s => σ s * y s) volume 0 t :=
    hσi.mul_continuousOn (h.continuousOn_infected.mono hI)
  have hyi : IntervalIntegrable y volume 0 t := (h.continuousOn_infected.mono hI).intervalIntegrable
  have e1 : ∫ s in (0 : ℝ)..t, y s * (σ₀ - σ s) =
      σ₀ * (∫ s in (0 : ℝ)..t, y s) - ∫ s in (0 : ℝ)..t, σ s * y s := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hyi.const_mul σ₀) hσy]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have e2 : ∫ s in (0 : ℝ)..t, γ * σ s * y s = γ * ∫ s in (0 : ℝ)..t, σ s * y s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  unfold firstIntegral
  rw [h.add_eq hσ hT ht, h.susceptible_eq_mul_exp hσ hT ht, e1, e2, mul_assoc, mul_assoc,
    ← exp_add, ← exp_add]
  congr 2
  ring

/-- **Every admissible control weakly increases the first integral.** Along a controlled
trajectory with an admissible control (`T ≥ 0`, `γ ≥ 0`), `x(0) ≥ 0` and `y(0) > 0`,
`t ↦ μ(x(t), y(t))` is monotone on `[0, T]`. -/
theorem firstIntegral_monotoneOn (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx : 0 ≤ x 0) (hy : 0 < y 0) :
    MonotoneOn (fun t => firstIntegral σ₀ (x t) (y t)) (Icc 0 T) := by
  intro a ha b hb hab
  simp only [h.firstIntegral_eq_mul_exp hσ hT ha, h.firstIntegral_eq_mul_exp hσ hT hb]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ))
    (mul_nonneg hx (exp_pos _).le)
  have hI : uIcc (0 : ℝ) b ⊆ Icc 0 T := by
    rw [uIcc_of_le hb.1]
    exact Icc_subset_Icc le_rfl hb.2
  have hσi := intervalIntegrable_mono_Icc (hσ.intervalIntegrable hT) hb.1 hb.2
  have hint : IntervalIntegrable (fun s => y s * (σ₀ - σ s)) volume 0 b :=
    (intervalIntegrable_const.sub hσi).continuousOn_mul (h.continuousOn_infected.mono hI)
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left hint
    (intervalIntegrable_mono_Icc hint ha.1 hab)]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hσ.ae_mem_Icc] with s hs hs'
  have hsT : s ∈ Icc 0 T := ⟨ha.1.trans hs'.1, hs'.2.trans hb.2⟩
  exact mul_nonneg (h.infected_pos hσ hT hy hsT).le (sub_nonneg.2 (hs hsT).2)

/-- **Every admissible control weakly increases the final susceptible fraction.** Along a
controlled trajectory with an admissible control (`T ≥ 0`, `γ ≥ 0`, `σ₀ > 0`) from
`x(0) > 0`, `y(0) > 0`, `t ↦ x∞(x(t), y(t))` is monotone on `[0, T]`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.2, Lemma 1. -/
theorem finalSusceptible_monotoneOn (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) (hσ₀ : 0 < σ₀) (hγ : 0 ≤ γ) (hx : 0 < x 0)
    (hy : 0 < y 0) : MonotoneOn (fun t => finalSusceptible σ₀ (x t) (y t)) (Icc 0 T) :=
  fun _ ha _ hb hab => (finalSusceptible_le_finalSusceptible_iff hσ₀
    (h.susceptible_pos hσ hT hx ha) (h.infected_pos hσ hT hy ha) (h.susceptible_pos hσ hT hx hb)
    (h.infected_pos hσ hT hy hb)).2
    (h.firstIntegral_monotoneOn hσ hT hγ hx.le hy ha hb hab)

/-- **Bounds on the final susceptible fraction under control.** Along a controlled trajectory
with an admissible control on `[0, T]` (`T ≥ 0`, `γ ≥ 0`, `σ₀ > 0`) from `x(0) > 0`,
`y(0) > 0`, `x∞(x(0), y(0)) ≤ x∞(x(T), y(T)) < 1/σ₀`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.2, Lemma 1 and the display after it. -/
theorem finalSusceptible_le (h : IsControlledSolution γ T σ x y)
    (hσ : IsAdmissibleControl σ₀ T σ) (hT : 0 ≤ T) (hσ₀ : 0 < σ₀) (hγ : 0 ≤ γ) (hx : 0 < x 0)
    (hy : 0 < y 0) :
    finalSusceptible σ₀ (x 0) (y 0) ≤ finalSusceptible σ₀ (x T) (y T) ∧
      finalSusceptible σ₀ (x T) (y T) < 1 / σ₀ :=
  ⟨h.finalSusceptible_monotoneOn hσ hT hσ₀ hγ hx hy ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT,
    (finalSusceptible_spec hσ₀ (h.susceptible_pos hσ hT hx ⟨hT, le_rfl⟩)
      (h.infected_pos hσ hT hy ⟨hT, le_rfl⟩)).2.1⟩

end IsControlledSolution

/-! ### The switching time -/

/-- **Switching threshold.** For a basic reproduction number `σ₀`, a recovery rate `γ` and an
intervention window `[0, T]`, the threshold at time `t < T` is
`θ(t) = 1 / (σ₀ (1 - e^{-γ (T - t)}))`. For `σ₀ > 0` and `γ > 0` it is positive, strictly
increasing in `t` and tends to `∞` as `t → T`. At `t = T` the convention `1 / 0 = 0` gives
`θ(T) = 0`, which is not that limit.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (21)–(22). -/
noncomputable def switchingThreshold (σ₀ γ T t : ℝ) : ℝ :=
  1 / (σ₀ * (1 - exp (-(γ * (T - t)))))

/-- **Switching time of the single-switch control.** Given the uncontrolled susceptible
trajectory `x(t) = x(t; σ₀, x₀, y₀)`, a time `t*` is the switching time when either
`x(0) ≤ 1 / (σ₀ (1 - e^{-γ T}))` and `t* = 0`, or `x(0) > 1 / (σ₀ (1 - e^{-γ T}))`,
`t* ∈ (0, T)` and `x(t*) = 1 / (σ₀ (1 - e^{-γ (T - t*)}))`
(`switchingThreshold`). For the uncontrolled SIR flow it exists and is unique
(`existsUnique_isSwitchingTime`).

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (21)–(22). -/
def IsSwitchingTime (σ₀ γ T : ℝ) (x : ℝ → ℝ) (t : ℝ) : Prop :=
  (x 0 ≤ switchingThreshold σ₀ γ T 0 ∧ t = 0) ∨
    (switchingThreshold σ₀ γ T 0 < x 0 ∧ t ∈ Ioo 0 T ∧ x t = switchingThreshold σ₀ γ T t)

private theorem one_sub_exp_pos {γ T t : ℝ} (hγ : 0 < γ) (ht : t < T) :
    0 < 1 - exp (-(γ * (T - t))) := by
  have : exp (-(γ * (T - t))) < 1 := exp_lt_one_iff.2 (by nlinarith)
  linarith

/-- Comparison with the threshold, cleared of denominators. -/
private theorem lt_switchingThreshold_iff {σ₀ γ T t v : ℝ} (hσ₀ : 0 < σ₀) (hγ : 0 < γ)
    (ht : t < T) :
    v < switchingThreshold σ₀ γ T t ↔ σ₀ * v * (1 - exp (-(γ * (T - t)))) - 1 < 0 := by
  have hE := one_sub_exp_pos hγ ht
  rw [switchingThreshold, lt_div_iff₀ (mul_pos hσ₀ hE)]
  constructor <;> intro h <;> nlinarith

private theorem eq_switchingThreshold_iff {σ₀ γ T t v : ℝ} (hσ₀ : 0 < σ₀) (hγ : 0 < γ)
    (ht : t < T) :
    v = switchingThreshold σ₀ γ T t ↔ σ₀ * v * (1 - exp (-(γ * (T - t)))) - 1 = 0 := by
  have hE := one_sub_exp_pos hγ ht
  rw [switchingThreshold, eq_div_iff (mul_pos hσ₀ hE).ne']
  constructor <;> intro h <;> linarith

/-- The switching function `σ₀ x(t) (1 - e^{-γ (T - t)}) - 1` is strictly decreasing on
`[0, T]` along the uncontrolled flow from `x(0) > 0`, `y(0) > 0`. -/
private theorem switchingFunction_strictAntiOn {γ σ₀ T : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hS : 0 < S 0)
    (hI : 0 < I 0) :
    StrictAntiOn (fun t => σ₀ * S t * (1 - exp (-(γ * (T - t)))) - 1) (Icc 0 T) := by
  have hSpos : ∀ t, 0 ≤ t → 0 < S t := fun t ht => (h.susceptible_pos_iff ht).2 hS
  have hIpos : ∀ t, 0 ≤ t → 0 < I t := fun t ht => (h.infected_pos_iff ht).2 hI
  have hSanti : StrictAntiOn S (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht => (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(h.hasDerivAt_susceptible t (le_of_lt ht)).deriv]
    have := mul_pos (mul_pos (mul_pos hγ hσ₀) (hSpos t ht.le)) (hIpos t ht.le)
    rw [div_one]
    linarith
  intro a ha b hb hab
  simp only
  have hEa : exp (-(γ * (T - a))) < exp (-(γ * (T - b))) := exp_lt_exp.2 (by nlinarith)
  have hEb : 0 ≤ 1 - exp (-(γ * (T - b))) := by
    have : exp (-(γ * (T - b))) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hb.2])
    linarith
  have hSab := hSanti ha.1 hb.1 hab
  have key : S b * (1 - exp (-(γ * (T - b)))) < S a * (1 - exp (-(γ * (T - a)))) := by
    nlinarith [mul_pos (hSpos a ha.1) (sub_pos.2 hEa), mul_nonneg (sub_nonneg.2 hSab.le) hEb]
  have := mul_lt_mul_of_pos_left key hσ₀
  linarith

/-- **Existence and uniqueness of the switching time.** Let `(S, I, R)` solve the uncontrolled
SIR system `S' = -γ σ₀ S I`, `I' = γ σ₀ S I - γ I`, `R' = γ I` (`IsSolution (γ * σ₀) γ 1 S I R`)
with `γ > 0`, `σ₀ > 0`, `S(0) > 0` and `I(0) > 0`, and let `T > 0`. Then there is exactly one
switching time `t*` (`IsSwitchingTime`): `t* = 0` if `S(0) ≤ 1 / (σ₀ (1 - e^{-γ T}))`, and
otherwise `t*` is the unique `t ∈ (0, T)` with `S(t) = 1 / (σ₀ (1 - e^{-γ (T - t)}))`. The proof
uses that `σ₀ S(t) (1 - e^{-γ (T - t)}) - 1` is strictly decreasing on `[0, T]` with value `-1`
at `T`, and the intermediate value theorem.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (21)–(22). -/
theorem existsUnique_isSwitchingTime {γ σ₀ T : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hS : 0 < S 0) (hI : 0 < I 0) : ∃! t, IsSwitchingTime σ₀ γ T S t := by
  set g := fun t => σ₀ * S t * (1 - exp (-(γ * (T - t)))) - 1 with hg
  have hanti : StrictAntiOn g (Icc 0 T) := switchingFunction_strictAntiOn h hγ hσ₀ hS hI
  rcases le_or_gt (S 0) (switchingThreshold σ₀ γ T 0) with h0 | h0
  · refine ⟨0, Or.inl ⟨h0, rfl⟩, fun t ht => ?_⟩
    rcases ht with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rfl
    · exact absurd h0 (not_le.2 h1)
  · have hg0 : 0 < g 0 := by
      have := (lt_switchingThreshold_iff (v := S 0) hσ₀ hγ hT).not
      push Not at this
      have h1 := this.1 h0.le
      rcases h1.eq_or_lt with h1 | h1
      · exfalso
        have := (eq_switchingThreshold_iff (v := S 0) hσ₀ hγ hT).2 h1.symm
        linarith
      · exact h1
    have hgT : g T = -1 := by simp [hg]
    have hcont : ContinuousOn g (Icc 0 T) := by
      refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        fun t ht => (h.hasDerivAt_susceptible t ht.1).continuousAt.continuousWithinAt) ?_)
        continuousOn_const
      fun_prop
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Ioo' hT.le hcont
      (show (0 : ℝ) ∈ Ioo (g T) (g 0) from ⟨by rw [hgT]; norm_num, hg0⟩)
    have hS_eq : S t = switchingThreshold σ₀ γ T t :=
      (eq_switchingThreshold_iff hσ₀ hγ ht.2).2 hgt
    refine ⟨t, Or.inr ⟨h0, ht, hS_eq⟩, fun t' ht' => ?_⟩
    rcases ht' with ⟨h1, -⟩ | ⟨-, ht'm, hS'⟩
    · exact absurd h1 (not_le.2 h0)
    · have hg' : g t' = 0 := (eq_switchingThreshold_iff hσ₀ hγ ht'm.2).1 hS'
      exact hanti.injOn (Ioo_subset_Icc_self ht'm) (Ioo_subset_Icc_self ht) (hg'.trans hgt.symm)

/-- **No interior crossing below the threshold.** Under the hypotheses of
`existsUnique_isSwitchingTime`, if `S(0) ≤ 1 / (σ₀ (1 - e^{-γ T}))`, then
`S(t) < 1 / (σ₀ (1 - e^{-γ (T - t)}))` for every `t ∈ (0, T)`, so the switching time is `0`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3. -/
theorem lt_switchingThreshold_of_le {γ σ₀ T : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hS : 0 < S 0) (hI : 0 < I 0) (h0 : S 0 ≤ switchingThreshold σ₀ γ T 0) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : S t < switchingThreshold σ₀ γ T t := by
  have hanti := switchingFunction_strictAntiOn (T := T) h hγ hσ₀ hS hI
  have hg0 : σ₀ * S 0 * (1 - exp (-(γ * (T - 0)))) - 1 ≤ 0 := by
    rcases h0.eq_or_lt with h0 | h0
    · exact ((eq_switchingThreshold_iff hσ₀ hγ hT).1 h0).le
    · exact ((lt_switchingThreshold_iff hσ₀ hγ hT).1 h0).le
  have := hanti ⟨le_rfl, hT.le⟩ (Ioo_subset_Icc_self ht) ht.1
  simp only at this
  exact (lt_switchingThreshold_iff hσ₀ hγ ht.2).2 (by linarith)

/-! ### The single-switch control -/

/-- **Single-switch control.** The bang–bang control with switch at `τ`: `σ(t) = σ₀` for
`t < τ` and `σ(t) = 0` for `t ≥ τ`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Eqs. (19)–(20). -/
noncomputable def singleSwitchControl (σ₀ τ t : ℝ) : ℝ :=
  if t < τ then σ₀ else 0

/-- **The single-switch control is admissible.** For `σ₀ ≥ 0`, every switch time `τ` and every
window `[0, T]`, the single-switch control is measurable with values in `{0, σ₀} ⊆ [0, σ₀]`. -/
theorem isAdmissibleControl_singleSwitchControl {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (T τ : ℝ) :
    IsAdmissibleControl σ₀ T (singleSwitchControl σ₀ τ) where
  measurable := Measurable.ite measurableSet_Iio measurable_const measurable_const
  ae_mem_Icc := Eventually.of_forall fun t _ => by
    unfold singleSwitchControl
    split_ifs
    · exact ⟨hσ₀, le_rfl⟩
    · exact ⟨le_rfl, hσ₀⟩

/-- **Single-switch objective.** For the uncontrolled infected trajectory `y`, the value
`I(τ) = (σ₀/γ) y(τ) (1 - e^{-γ (T - τ)})` of `∫₀ᵀ y (σ₀ - σ)` for the single-switch control with
switch at `τ` (`IsControlledSolution.integral_singleSwitch`).

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3 (the formula
for `I`). -/
noncomputable def singleSwitchIntegral (σ₀ γ T : ℝ) (y : ℝ → ℝ) (τ : ℝ) : ℝ :=
  σ₀ / γ * y τ * (1 - exp (-(γ * (T - τ))))

/-- **Exact objective of a single-switch control.** Let `(x, y)` be a controlled trajectory on
`[0, T]` for the single-switch control with switch at `τ ∈ [0, T]`, with `σ₀ ≥ 0` and `γ > 0`.
Then `∫₀ᵀ y (σ₀ - σ) = (σ₀/γ) y(τ) (1 - e^{-γ (T - τ)})`: on `[τ, T]` the infected fraction
decays as `y(t) = y(τ) e^{-γ (t - τ)}`, and `σ = σ₀` before `τ`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3 (the formula
for `I`). -/
theorem IsControlledSolution.integral_singleSwitch {σ₀ γ T τ : ℝ} {x y : ℝ → ℝ}
    (h : IsControlledSolution γ T (singleSwitchControl σ₀ τ) x y) (hσ₀ : 0 ≤ σ₀) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..T, y s * (σ₀ - singleSwitchControl σ₀ τ s) =
      σ₀ / γ * y τ * (1 - exp (-(γ * (T - τ)))) := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have hσ := isAdmissibleControl_singleSwitchControl hσ₀ T τ
  have hI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hint : IntervalIntegrable (fun s => y s * (σ₀ - singleSwitchControl σ₀ τ s)) volume 0 T :=
    (intervalIntegrable_const.sub (hσ.intervalIntegrable hT)).continuousOn_mul
      (hI ▸ h.continuousOn_infected)
  -- After the switch the infected fraction decays exponentially.
  have hdecay : ∀ s ∈ Icc τ T, y s = y τ * exp (-(γ * (s - τ))) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hτ.1.trans hs.1, hs.2⟩
    have hg : IntervalIntegrable (fun r => γ * singleSwitchControl σ₀ τ r * x r - γ) volume 0 T :=
      ((hσ.intervalIntegrable hT).const_mul γ |>.mul_continuousOn
        (hI ▸ h.continuousOn_susceptible)).sub intervalIntegrable_const
    rw [h.infected_eq_mul_exp hσ hT hsT, h.infected_eq_mul_exp hσ hT hτ,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mono_Icc hg hτ.1 hτ.2)
        ((intervalIntegrable_mono_Icc hg hsT.1 hs.2).mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le hsT.1]
          exact Icc_subset_Icc hτ.1 le_rfl)),
      exp_add, mul_assoc]
    congr 2
    rw [intervalIntegral.integral_congr (g := fun _ => -γ) fun r hr => by
      rw [uIcc_of_le hs.1] at hr
      simp [singleSwitchControl, not_lt.2 hr.1]]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc hint hτ.1 hτ.2)
    ((hint.mono_set (by rw [uIcc_of_le hτ.2, hI]; exact Icc_subset_Icc hτ.1 le_rfl)))]
  have hfirst : ∫ s in (0 : ℝ)..τ, y s * (σ₀ - singleSwitchControl σ₀ τ s) = 0 := by
    have hne : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    filter_upwards [hne] with s hs hsI
    rw [uIoc_of_le hτ.1] at hsI
    simp [singleSwitchControl, lt_of_le_of_ne hsI.2 hs]
  have hsecond : ∫ s in τ..T, y s * (σ₀ - singleSwitchControl σ₀ τ s) =
      ∫ s in τ..T, σ₀ * y τ * exp (-(γ * (s - τ))) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hτ.2] at hs
    simp only [singleSwitchControl, not_lt.2 hs.1, ↓reduceIte, sub_zero, hdecay s hs]
    ring
  rw [hfirst, hsecond, zero_add]
  have hderiv : ∀ s ∈ uIcc τ T, HasDerivAt (fun s => -(σ₀ / γ * y τ * exp (-(γ * (s - τ)))))
      (σ₀ * y τ * exp (-(γ * (s - τ)))) s := by
    intro s _
    have := ((((hasDerivAt_id' s).sub_const τ).const_mul γ).fun_neg.exp.const_mul
      (σ₀ / γ * y τ)).fun_neg
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  ring

/-- **Value of a single-switch control.** Under the hypotheses of
`IsControlledSolution.integral_singleSwitch`, the first integral at the end of the window is
`μ(x(T), y(T)) = μ(x(0), y(0)) e^{σ₀ y(τ) (1 - e^{-γ (T - τ)})}`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3. -/
theorem IsControlledSolution.firstIntegral_singleSwitch {σ₀ γ T τ : ℝ} {x y : ℝ → ℝ}
    (h : IsControlledSolution γ T (singleSwitchControl σ₀ τ) x y) (hσ₀ : 0 ≤ σ₀) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 T) :
    firstIntegral σ₀ (x T) (y T) =
      firstIntegral σ₀ (x 0) (y 0) * exp (γ * singleSwitchIntegral σ₀ γ T y τ) := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  rw [h.firstIntegral_eq_mul_exp (isAdmissibleControl_singleSwitchControl hσ₀ T τ) hT
    ⟨hT, le_rfl⟩, h.integral_singleSwitch hσ₀ hγ hτ, singleSwitchIntegral]

/-- **Derivative of the single-switch objective in the switching time.** Let `(S, I, R)` solve
the uncontrolled SIR system (`IsSolution (γ * σ₀) γ 1 S I R`) with `γ ≠ 0`. For `τ ≥ 0`, the
objective `J(τ) = (σ₀/γ) I(τ) (1 - e^{-γ (T - τ)})` (`singleSwitchIntegral`) has derivative
`dJ/dτ = σ₀ I(τ) [σ₀ S(τ) (1 - e^{-γ (T - τ)}) - 1]`. Here `J(τ)` is the value of the objective
`I = ∫₀ᵀ y (σ₀ - σ)` under the single-switch control with switch at `τ`, for a trajectory that
follows the uncontrolled flow until `τ` (`IsControlledSolution.integral_singleSwitch`).

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3, Eq. (23). -/
theorem hasDerivAt_singleSwitchIntegral {γ σ₀ T τ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : γ ≠ 0) (hτ : 0 ≤ τ) :
    HasDerivAt (singleSwitchIntegral σ₀ γ T I)
      (σ₀ * I τ * (σ₀ * S τ * (1 - exp (-(γ * (T - τ)))) - 1)) τ := by
  have hE := (((((hasDerivAt_id' τ).const_sub T).const_mul γ).fun_neg.exp).const_sub 1)
  have := ((h.hasDerivAt_infected τ hτ).const_mul (σ₀ / γ)).fun_mul hE
  unfold singleSwitchIntegral
  convert this using 1
  field_simp
  ring

/-- **The derivative of the single-switch objective vanishes only at the switching time.** Let
`(S, I, R)` solve the uncontrolled SIR system (`IsSolution (γ * σ₀) γ 1 S I R`) with `γ > 0`,
`σ₀ > 0`, `S(0) > 0`, `I(0) > 0`, and let `T > 0`. For `τ ∈ (0, T)`, the derivative
`σ₀ I(τ) [σ₀ S(τ) (1 - e^{-γ (T - τ)}) - 1]` of `hasDerivAt_singleSwitchIntegral`
vanishes iff `τ` is the switching time (`IsSwitchingTime`).

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3, Eqs. (22)–(23). -/
theorem singleSwitchIntegral_deriv_eq_zero_iff {γ σ₀ T τ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hS : 0 < S 0)
    (hI : 0 < I 0) (hτ : τ ∈ Ioo 0 T) :
    σ₀ * I τ * (σ₀ * S τ * (1 - exp (-(γ * (T - τ)))) - 1) = 0 ↔ IsSwitchingTime σ₀ γ T S τ := by
  have hT : 0 < T := hτ.1.trans hτ.2
  have hIτ : 0 < I τ := (h.infected_pos_iff hτ.1.le).2 hI
  rw [mul_eq_zero, or_iff_right (mul_pos hσ₀ hIτ).ne', ← eq_switchingThreshold_iff hσ₀ hγ hτ.2]
  constructor
  · intro heq
    refine Or.inr ⟨?_, hτ, heq⟩
    have hanti := switchingFunction_strictAntiOn (T := T) h hγ hσ₀ hS hI
    have := hanti ⟨le_rfl, hT.le⟩ (Ioo_subset_Icc_self hτ) hτ.1
    simp only at this
    have h0 := (eq_switchingThreshold_iff hσ₀ hγ hτ.2).1 heq
    exact lt_of_not_ge fun hle => by
      rcases hle.eq_or_lt with hle | hle
      · linarith [(eq_switchingThreshold_iff hσ₀ hγ hT).1 hle]
      · linarith [(lt_switchingThreshold_iff hσ₀ hγ hT).1 hle]
  · rintro (⟨-, rfl⟩ | ⟨-, -, heq⟩)
    · exact absurd hτ.1 (lt_irrefl 0)
    · exact heq

/-- **The switching time maximizes the single-switch objective.** Let `(S, I, R)` solve the
uncontrolled SIR system (`IsSolution (γ * σ₀) γ 1 S I R`) with `γ > 0`, `σ₀ > 0`, `S(0) > 0`,
`I(0) > 0`, let `T > 0` and let `t*` be the switching time (`IsSwitchingTime`). Then for every
`τ ∈ [0, T]` with `τ ≠ t*`, `J(τ) < J(t*)`, where `J(τ) = (σ₀/γ) I(τ) (1 - e^{-γ (T - τ)})`
(`singleSwitchIntegral`): `J` increases strictly on `[0, t*]` and decreases strictly on
`[t*, T]`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3. -/
theorem singleSwitchIntegral_lt_of_isSwitchingTime {γ σ₀ T tstar τ : ℝ}
    {S I R : ℝ → ℝ} (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hT : 0 < T) (hS : 0 < S 0) (hI : 0 < I 0) (ht : IsSwitchingTime σ₀ γ T S tstar)
    (hτ : τ ∈ Icc 0 T) (hne : τ ≠ tstar) :
    singleSwitchIntegral σ₀ γ T I τ < singleSwitchIntegral σ₀ γ T I tstar := by
  set J := singleSwitchIntegral σ₀ γ T I with hJ
  set g := fun t => σ₀ * S t * (1 - exp (-(γ * (T - t)))) - 1 with hg
  have hanti : StrictAntiOn g (Icc 0 T) := switchingFunction_strictAntiOn h hγ hσ₀ hS hI
  have hIpos : ∀ t, 0 ≤ t → 0 < I t := fun t ht => (h.infected_pos_iff ht).2 hI
  have hJd : ∀ t, 0 ≤ t → HasDerivAt J (σ₀ * I t * g t) t := fun t ht =>
    hasDerivAt_singleSwitchIntegral h hγ.ne' ht
  -- The switching time lies in `[0, T)` and the switching function is `≤ 0` there.
  have htmem : tstar ∈ Ico 0 T ∧ g tstar ≤ 0 ∧ ∀ t ∈ Ioo 0 tstar, 0 < g t := by
    rcases ht with ⟨h0, rfl⟩ | ⟨-, htm, heq⟩
    · refine ⟨⟨le_rfl, hT⟩, ?_, fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl 0)⟩
      rcases h0.eq_or_lt with h0 | h0
      · exact ((eq_switchingThreshold_iff hσ₀ hγ hT).1 h0).le
      · exact ((lt_switchingThreshold_iff hσ₀ hγ hT).1 h0).le
    · have hg0 : g tstar = 0 := (eq_switchingThreshold_iff hσ₀ hγ htm.2).1 heq
      refine ⟨⟨htm.1.le, htm.2⟩, hg0.le, fun t htt => ?_⟩
      have := hanti ⟨htt.1.le, (htt.2.trans htm.2).le⟩ (Ioo_subset_Icc_self htm) htt.2
      linarith
  obtain ⟨⟨ht0, htT⟩, hgt, hgpos⟩ := htmem
  have hcontJ : ContinuousOn J (Icc 0 T) := fun t ht => (hJd t ht.1).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · -- `τ < t*`: `J` is strictly increasing on `[0, t*]`.
    have hmono : StrictMonoOn J (Icc 0 tstar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 tstar)
        (hcontJ.mono (Icc_subset_Icc le_rfl htT.le)) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hJd t ht.1.le).deriv]
      exact mul_pos (mul_pos hσ₀ (hIpos t ht.1.le)) (hgpos t ht)
    exact hmono ⟨hτ.1, hlt.le⟩ ⟨ht0, le_rfl⟩ hlt
  · -- `τ > t*`: `J` is strictly decreasing on `[t*, T]`.
    have hanti' : StrictAntiOn J (Icc tstar T) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc tstar T)
        (hcontJ.mono (Icc_subset_Icc ht0 le_rfl)) fun t ht => ?_
      rw [interior_Icc] at ht
      have h0t : 0 ≤ t := ht0.trans ht.1.le
      rw [(hJd t h0t).deriv]
      have : g t < g tstar := hanti ⟨ht0, htT.le⟩ ⟨h0t, ht.2.le⟩ ht.1
      exact mul_neg_of_pos_of_neg (mul_pos hσ₀ (hIpos t h0t)) (by linarith)
    exact hanti' ⟨le_rfl, htT.le⟩ ⟨hgt'.le, hτ.2⟩ hgt'

/-- **The single-switch trajectory.** Let `(S, I, R)` solve the uncontrolled SIR system
(`IsSolution (γ * σ₀) γ 1 S I R`) and let `τ ∈ [0, T]`. Then the single-switch control with
switch at `τ` has a controlled trajectory `(x, y)` on `[0, T]` that follows the uncontrolled flow
until `τ` and then stays at `x = S(τ)` while `y` decays: `x(t) = S(t)`, `y(t) = I(t)` for
`t ∈ [0, τ]`, and `x(t) = S(τ)`, `y(t) = I(τ) e^{-γ (t - τ)}` for `t ∈ [τ, T]`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3 (proof of Lemma 4: the `σ = 0`
segments travel straight down). -/
theorem exists_isControlledSolution_singleSwitch {γ σ₀ T τ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hσ₀ : 0 ≤ σ₀) (hτ : τ ∈ Icc 0 T) :
    ∃ x y : ℝ → ℝ, IsControlledSolution γ T (singleSwitchControl σ₀ τ) x y ∧
      (∀ t ∈ Icc 0 τ, x t = S t ∧ y t = I t) ∧
      ∀ t ∈ Icc τ T, x t = S τ ∧ y t = I τ * exp (-(γ * (t - τ))) := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  set x : ℝ → ℝ := fun t => S (min t τ) with hx
  set y : ℝ → ℝ := fun t => I (min t τ) * exp (-(γ * max (t - τ) 0)) with hy
  have hSc : ContinuousOn S (Ici 0) :=
    fun t ht => (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Ici 0) :=
    fun t ht => (h.hasDerivAt_infected t ht).continuousAt.continuousWithinAt
  have hmaps : MapsTo (fun t : ℝ => min t τ) (Icc 0 T) (Ici 0) :=
    fun t ht => le_min ht.1 hτ.1
  have hxc : ContinuousOn x (Icc 0 T) :=
    hSc.comp (continuous_id.min continuous_const).continuousOn hmaps
  have hyc : ContinuousOn y (Icc 0 T) :=
    (hIc.comp (continuous_id.min continuous_const).continuousOn hmaps).mul
      (by fun_prop)
  have hbefore : ∀ t ∈ Icc 0 τ, x t = S t ∧ y t = I t := fun t ht => by
    simp [hx, hy, min_eq_left ht.2, max_eq_right (sub_nonpos.2 ht.2)]
  have hafter : ∀ t ∈ Icc τ T, x t = S τ ∧ y t = I τ * exp (-(γ * (t - τ))) := fun t ht => by
    simp [hx, hy, min_eq_right ht.1, max_eq_left (sub_nonneg.2 ht.1)]
  have hσ := isAdmissibleControl_singleSwitchControl hσ₀ T τ
  have hI0 : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hA : IntervalIntegrable (fun s => γ * singleSwitchControl σ₀ τ s * x s * y s) volume 0 T :=
    ((hσ.intervalIntegrable hT).const_mul γ |>.mul_continuousOn (hI0 ▸ hxc)).mul_continuousOn
      (hI0 ▸ hyc)
  have hB : IntervalIntegrable (fun s => γ * singleSwitchControl σ₀ τ s * x s * y s - γ * y s)
      volume 0 T := hA.sub ((hI0 ▸ hyc).intervalIntegrable.const_mul γ)
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → uIcc a b ⊆ uIcc 0 T := fun ha hab hbT => by
    rw [uIcc_of_le hab, hI0]
    exact Icc_subset_Icc ha hbT
  have hne : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
  -- Before the switch: the classical equations of the uncontrolled flow.
  have hpre : ∀ m ∈ Icc 0 τ,
      (∫ s in (0 : ℝ)..m, γ * singleSwitchControl σ₀ τ s * x s * y s) = S 0 - S m ∧
      (∫ s in (0 : ℝ)..m, (γ * singleSwitchControl σ₀ τ s * x s * y s - γ * y s)) =
        I m - I 0 := by
    intro m hm
    have hcongr : ∀ s ∈ uIoc (0 : ℝ) m, s ≠ τ → singleSwitchControl σ₀ τ s = σ₀ ∧ x s = S s ∧
        y s = I s := fun s hs hsτ => by
      rw [uIoc_of_le hm.1] at hs
      have hlt : s < τ := lt_of_le_of_ne (hs.2.trans hm.2) hsτ
      exact ⟨by simp [singleSwitchControl, hlt], hbefore s ⟨hs.1.le, hlt.le⟩⟩
    have hd : ∀ s ∈ uIcc (0 : ℝ) m, HasDerivAt S (-(γ * σ₀ * S s * I s / 1)) s ∧
        HasDerivAt I (γ * σ₀ * S s * I s / 1 - γ * I s) s := fun s hs => by
      rw [uIcc_of_le hm.1] at hs
      exact ⟨h.hasDerivAt_susceptible s hs.1, h.hasDerivAt_infected s hs.1⟩
    have hcS : ContinuousOn S (uIcc 0 m) := hSc.mono fun s hs => by
      rw [uIcc_of_le hm.1] at hs
      exact hs.1
    have hcI : ContinuousOn I (uIcc 0 m) := hIc.mono fun s hs => by
      rw [uIcc_of_le hm.1] at hs
      exact hs.1
    constructor
    · rw [intervalIntegral.integral_congr_ae (g := fun s => -(-(γ * σ₀ * S s * I s / 1))) ?_,
        intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => (hd s hs).1) (by
            apply ContinuousOn.intervalIntegrable
            exact ((continuousOn_const.mul hcS).mul hcI).div_const 1 |>.neg)]
      · ring
      · filter_upwards [hne] with s hsτ hs
        obtain ⟨h1, h2, h3⟩ := hcongr s hs hsτ
        rw [h1, h2, h3]
        ring
    · rw [intervalIntegral.integral_congr_ae (g := fun s => γ * σ₀ * S s * I s / 1 - γ * I s) ?_,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hd s hs).2) (by
          apply ContinuousOn.intervalIntegrable
          exact (((continuousOn_const.mul hcS).mul hcI).div_const 1).sub
            (continuousOn_const.mul hcI))]
      filter_upwards [hne] with s hsτ hs
      obtain ⟨h1, h2, h3⟩ := hcongr s hs hsτ
      rw [h1, h2, h3, div_one]
  -- After the switch: no new infections and exponential recovery.
  have hpost : ∀ t ∈ Icc τ T,
      (∫ s in τ..t, γ * singleSwitchControl σ₀ τ s * x s * y s) = 0 ∧
      (∫ s in τ..t, (γ * singleSwitchControl σ₀ τ s * x s * y s - γ * y s)) =
        I τ * exp (-(γ * (t - τ))) - I τ := by
    intro t ht
    have hzero : ∀ s ∈ uIcc τ t, singleSwitchControl σ₀ τ s = 0 := fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp [singleSwitchControl, not_lt.2 hs.1]
    constructor
    · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => by
        simp only [hzero s hs, mul_zero, zero_mul], intervalIntegral.integral_zero]
    · have hderiv : ∀ s ∈ uIcc τ t, HasDerivAt (fun s => I τ * exp (-(γ * (s - τ))))
          (-(γ * (I τ * exp (-(γ * (s - τ)))))) s := fun s _ => by
        have := (((hasDerivAt_id' s).sub_const τ).const_mul γ).fun_neg.exp.const_mul (I τ)
        convert this using 1
        ring
      rw [intervalIntegral.integral_congr (g := fun s => -(γ * (I τ * exp (-(γ * (s - τ))))))
        fun s hs => by
          have hs' : s ∈ Icc τ T := by
            rw [uIcc_of_le ht.1] at hs
            exact ⟨hs.1, hs.2.trans ht.2⟩
          simp only [hzero s hs, mul_zero, zero_mul, zero_sub, (hafter s hs').2],
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (by apply Continuous.intervalIntegrable; fun_prop)]
      simp
  have hx0 : x 0 = S 0 := (hbefore 0 ⟨le_rfl, hτ.1⟩).1
  have hy0 : y 0 = I 0 := (hbefore 0 ⟨le_rfl, hτ.1⟩).2
  refine ⟨x, y, ⟨hxc, hyc, fun t ht => ?_, fun t ht => ?_⟩, hbefore, hafter⟩
  · rcases le_or_gt t τ with htτ | htτ
    · rw [(hbefore t ⟨ht.1, htτ⟩).1, hx0, (hpre t ⟨ht.1, htτ⟩).1]
      ring
    · rw [(hafter t ⟨htτ.le, ht.2⟩).1, hx0,
        ← intervalIntegral.integral_add_adjacent_intervals (hA.mono_set (hsub le_rfl hτ.1 hτ.2))
          (hA.mono_set (hsub hτ.1 htτ.le ht.2)), (hpre τ ⟨hτ.1, le_rfl⟩).1,
        (hpost t ⟨htτ.le, ht.2⟩).1]
      ring
  · rcases le_or_gt t τ with htτ | htτ
    · rw [(hbefore t ⟨ht.1, htτ⟩).2, hy0, (hpre t ⟨ht.1, htτ⟩).2]
      ring
    · rw [(hafter t ⟨htτ.le, ht.2⟩).2, hy0,
        ← intervalIntegral.integral_add_adjacent_intervals (hB.mono_set (hsub le_rfl hτ.1 hτ.2))
          (hB.mono_set (hsub hτ.1 htτ.le ht.2)), (hpre τ ⟨hτ.1, le_rfl⟩).2,
        (hpost t ⟨htτ.le, ht.2⟩).2]
      ring

/-- **The switching time is the best single switch.** Let `(S, I, R)` solve the uncontrolled
SIR system (`IsSolution (γ * σ₀) γ 1 S I R`) with `γ > 0`, `σ₀ > 0`, `S(0) > 0`, `I(0) > 0`, let
`T > 0` and let `t*` be the switching time (`IsSwitchingTime`). Let `(x*, y*)` and `(x, y)` be
controlled trajectories on `[0, T]` for the single-switch controls with switches at `t*` and at
`τ ∈ [0, T]`, `τ ≠ t*`, both starting at `(S(0), I(0))` and agreeing with the uncontrolled flow
at their switch times (`y*(t*) = I(t*)`, `y(τ) = I(τ)`; such trajectories exist by
`exists_isControlledSolution_singleSwitch`). Then
`x∞(x(T), y(T)) < x∞(x*(T), y*(T))`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, proof of Theorem 3. -/
theorem finalSusceptible_singleSwitch_lt {γ σ₀ T tstar τ : ℝ} {S I R x y xs ys : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hS : 0 < S 0) (hI : 0 < I 0) (ht : IsSwitchingTime σ₀ γ T S tstar)
    (hs : IsControlledSolution γ T (singleSwitchControl σ₀ tstar) xs ys)
    (hxs0 : xs 0 = S 0) (hys0 : ys 0 = I 0) (hys : ys tstar = I tstar)
    (hc : IsControlledSolution γ T (singleSwitchControl σ₀ τ) x y)
    (hx0 : x 0 = S 0) (hy0 : y 0 = I 0) (hyτ : y τ = I τ) (hτ : τ ∈ Icc 0 T) (hne : τ ≠ tstar) :
    finalSusceptible σ₀ (x T) (y T) < finalSusceptible σ₀ (xs T) (ys T) := by
  have htmem : tstar ∈ Icc 0 T := by
    rcases ht with ⟨-, rfl⟩ | ⟨-, htm, -⟩
    · exact ⟨le_rfl, hT.le⟩
    · exact Ioo_subset_Icc_self htm
  have hσ := isAdmissibleControl_singleSwitchControl hσ₀.le T τ
  have hσs := isAdmissibleControl_singleSwitchControl hσ₀.le T tstar
  have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  rw [finalSusceptible_lt_finalSusceptible_iff hσ₀
    (hc.susceptible_pos hσ hT.le (hx0 ▸ hS) hTm) (hc.infected_pos hσ hT.le (hy0 ▸ hI) hTm)
    (hs.susceptible_pos hσs hT.le (hxs0 ▸ hS) hTm) (hs.infected_pos hσs hT.le (hys0 ▸ hI) hTm),
    hc.firstIntegral_singleSwitch hσ₀.le hγ hτ, hs.firstIntegral_singleSwitch hσ₀.le hγ htmem,
    hx0, hy0, hxs0, hys0]
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 (mul_lt_mul_of_pos_left ?_ hγ))
    (firstIntegral_pos _ hS)
  have hJ := singleSwitchIntegral_lt_of_isSwitchingTime h hγ hσ₀ hT hS hI ht hτ hne
  simpa only [singleSwitchIntegral, hyτ, hys] using hJ

end Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
