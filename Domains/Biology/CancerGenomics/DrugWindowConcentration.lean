/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
public import MathlibExt.Analysis.ODE.ScalarRelaxation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.ODE.ConstantInputRelaxation

/-!
# Drug concentration under a time-varying supply, and a therapeutic window

In the anti-tumor therapy model of Kovtanyuk, Kuttler, Koshel and Chebotarev the normalized drug
concentration `s(t)` in tissue is driven by the drug supply `u(t)` through the one-compartment
equation with first-order elimination at rate `M₀ > 0`,

  `s'(t) + M₀ s(t) = u(t)`,   `s(0) = 0`,

and treatment must keep `s` inside a **therapeutic window**: below a toxicity ceiling `s₊` during
the whole treatment `(0, T)`, and above an efficacy floor `s₋` after a loading period, on
`(t₀, T)`. The penalty method replaces the window by the penalties
`f₁(s) = (s - s₊)₊²` and `f₂(s) = (s₋ - s)₊²`.

The concentration is the variation-of-constants (Duhamel) integral
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ` (`drugConcentration`), the relaxation
`MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation M₀ u 0` of the scalar linear equation.
For a supply `u` integrable on `[0, T]` it is the unique Carathéodory (absolutely continuous,
almost-everywhere) solution of the equation on `[0, T]`, in the sense of
`MathlibExt.Analysis.ODE.Caratheodory.IsSolution` with state operator `s ↦ -M₀ s` and input
operator the identity.

## Main results

* `isSolution_drugConcentration`, `eqOn_drugConcentration`: the Duhamel integral solves the
  equation, and every solution equals it on `[0, T]`.
* `continuousOn_drugConcentration`, `hasDerivAt_drugConcentration`: continuity on `[0, T]` and
  the classical equation `s' + M₀ s = u` at continuity points of `u`.
* `drugConcentration_nonneg`, `abs_drugConcentration_le_sqrt`: a nonnegative supply gives a
  nonnegative concentration, and `|s(t)| ≤ √t (∫₀ᵗ u²)^{1/2}`.
* `drugConcentration_const`, `drugConcentration_loadingRate`, `inWindow_loadingRate`: under the
  compatibility condition `(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊` the constant loading
  infusion `M₀ s₋ / (1 - e^{-M₀ t₀})` keeps the concentration in the window.
* `not_inWindow_of_lt`: a window whose floor lies above its ceiling, `s₊ < s₋` with
  `0 ≤ t₀ < T`, admits no concentration profile at all.
* `hasDerivAt_ceilingPenalty`, `hasDerivAt_floorPenalty`, `windowPenalty_eq_zero_iff`: the
  penalties are continuously differentiable, and the penalty functional of a continuous profile
  vanishes exactly on the window.

## References

* A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model*, arXiv:2407.08345 (2024), Sections 2–4,
  <https://doi.org/10.48550/arXiv.2407.08345>; published in 2024 Days on Diffraction (DD),
  90–95, <https://doi.org/10.1109/dd62861.2024.10767971>. Locators refer to the arXiv version.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Domains.Biology.CancerGenomics.DrugWindowConcentration

open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation)
open MathlibExt.Analysis.ODE.Caratheodory (IsSolution variationOfConstants
  isSolution_variationOfConstants)

/-! ### The pharmacokinetic equation -/

/-- **Drug concentration under a supply schedule.** The normalized tissue concentration driven by
the supply `u` with first-order elimination rate `M₀`,
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`, the variation-of-constants solution of
`s'(t) + M₀ s(t) = u(t)`, `s(0) = 0` (`isSolution_drugConcentration`). It is the relaxation
`relaxation M₀ u 0` with zero initial value. It is defined for every real `t`, as an oriented
interval integral, and is used for `t ∈ [0, T]`; for a supply that is not interval integrable the
integral takes Lean's value `0`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (2) and the proof of Lemma 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def drugConcentration (M₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  relaxation M₀ u 0 t

/-- **Duhamel form of the drug concentration.** For every elimination rate `M₀`, supply `u` and
time `t`, `s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`. -/
theorem drugConcentration_eq_integral (M₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    drugConcentration M₀ u t = ∫ τ in (0)..t, exp (-M₀ * (t - τ)) * u τ := by
  simp [drugConcentration, relaxation]

@[simp]
theorem drugConcentration_zero (M₀ : ℝ) (u : ℝ → ℝ) : drugConcentration M₀ u 0 = 0 := by
  simp [drugConcentration_eq_integral]

private theorem exp_smul_neg_id (M r v : ℝ) :
    (NormedSpace.exp (r • ((-M) • ContinuousLinearMap.id ℝ ℝ))) v = exp (-M * r) * v := by
  have h : r • ((-M) • ContinuousLinearMap.id ℝ ℝ) = algebraMap ℝ (ℝ →L[ℝ] ℝ) (-M * r) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, ContinuousLinearMap.one_def, mul_comm]
  rw [h, ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ]
  simp

/-- **The Duhamel integral solves the pharmacokinetic equation.** For every elimination rate `M₀`,
horizon `T ≥ 0` and supply `u` integrable on `[0, T]`, the concentration
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ` is a Carathéodory solution of `s' = -M₀ s + u` on `[0, T]`
with `s(0) = 0`: it is absolutely continuous on `[0, T]` and satisfies the equation at almost every
`t ∈ [0, T]` (`MathlibExt.Analysis.ODE.Caratheodory.IsSolution`, state operator `s ↦ -M₀ s`, input
operator the identity). For `u ∈ L²(0, T)` this is the source's `H¹(0, T)` solution `s = B(u)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (2) and the proof of Lemma 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem isSolution_drugConcentration {M₀ T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) :
    IsSolution ((-M₀) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 T u 0
      (drugConcentration M₀ u) := by
  have h : variationOfConstants ((-M₀) • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) 0 u 0 = drugConcentration M₀ u := by
    funext t
    simp only [variationOfConstants, map_zero, zero_add, drugConcentration, relaxation, zero_mul,
      exp_smul_neg_id, ContinuousLinearMap.id_apply]
  rw [← h]
  exact isSolution_variationOfConstants hT hu

/-- **Uniqueness: every solution is the Duhamel integral.** For every elimination rate `M₀`,
horizon `T ≥ 0` and supply `u` integrable on `[0, T]`, a Carathéodory solution `s` of
`s' + M₀ s = u`, `s(0) = 0` on `[0, T]` (absolutely continuous, the equation almost everywhere)
equals `∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ` at every `t ∈ [0, T]`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (2) and the proof of Lemma 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem eqOn_drugConcentration {M₀ T : ℝ} {u s : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T))
    (hs : IsSolution ((-M₀) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 T u 0
      s) :
    EqOn s (drugConcentration M₀ u) (Icc 0 T) :=
  hs.eqOn hT hu (isSolution_drugConcentration hT hu)

/-- **Continuity of the concentration.** For every elimination rate `M₀`, horizon `T ≥ 0` and
supply `u` integrable on `[0, T]`, the concentration is continuous on `[0, T]`. -/
theorem continuousOn_drugConcentration {M₀ T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) : ContinuousOn (drugConcentration M₀ u) (Icc 0 T) := by
  simpa [uIcc_of_le hT] using (isSolution_drugConcentration (M₀ := M₀) hT hu).1.continuousOn

/-- **Classical form of the pharmacokinetic equation.** For every elimination rate `M₀` and
locally integrable supply `u`, at every time `t` where `u` is continuous the concentration is
differentiable with `s'(t) = u(t) - M₀ s(t)`, i.e. `s'(t) + M₀ s(t) = u(t)`. -/
theorem hasDerivAt_drugConcentration {M₀ t : ℝ} {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b) (ht : ContinuousAt u t) :
    HasDerivAt (drugConcentration M₀ u) (u t - M₀ * drugConcentration M₀ u t) t :=
  hasDerivAt_relaxation 0 hu ht

/-- **A nonnegative supply gives a nonnegative concentration.** For every elimination rate `M₀`
and time `t ≥ 0`, if the supply satisfies `u ≥ 0` almost everywhere on `[0, t]`, then
`s(t) ≥ 0`. -/
theorem drugConcentration_nonneg {M₀ t : ℝ} {u : ℝ → ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ᵐ[volume.restrict (Icc 0 t)] u) : 0 ≤ drugConcentration M₀ u t := by
  rw [drugConcentration_eq_integral]
  refine integral_nonneg_of_ae_restrict ht ?_
  filter_upwards [hu] with τ hτ
  exact mul_nonneg (exp_pos _).le hτ

/-- **Pointwise bound on the concentration.** For every elimination rate `M₀ ≥ 0`, time `t ≥ 0`
and supply `u` with `u` and `u²` integrable on `[0, t]`,
`|s(t)| ≤ √t · (∫₀ᵗ u²)^{1/2}`; in particular `|s(t)| ≤ √t ‖u‖_{L²(0, T)}` for `t ∈ [0, T]`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Lemma 1, first estimate (5),
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem abs_drugConcentration_le_sqrt {M₀ t : ℝ} {u : ℝ → ℝ} (hM : 0 ≤ M₀) (ht : 0 ≤ t)
    (hu : IntervalIntegrable u volume 0 t)
    (hu2 : IntervalIntegrable (fun τ => u τ ^ 2) volume 0 t) :
    |drugConcentration M₀ u t| ≤ √t * √(∫ τ in (0)..t, u τ ^ 2) := by
  set A := ∫ τ in (0)..t, |u τ| with hA
  set B := ∫ τ in (0)..t, u τ ^ 2 with hB
  have hcont : ContinuousOn (fun τ => exp (-M₀ * (t - τ))) (uIcc 0 t) :=
    (by fun_prop : Continuous fun τ => exp (-M₀ * (t - τ))).continuousOn
  have h1 : |drugConcentration M₀ u t| ≤ A := by
    rw [drugConcentration_eq_integral]
    refine (abs_integral_le_integral_abs ht).trans (integral_mono_on ht
      (hu.continuousOn_mul hcont).abs hu.abs fun τ hτ => ?_)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have : exp (-M₀ * (t - τ)) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [hτ.2])
    exact mul_le_of_le_one_left (abs_nonneg _) this
  have hA0 : 0 ≤ A := integral_nonneg ht fun τ _ => abs_nonneg _
  have hsq : A ^ 2 ≤ t * B := by
    have hexp : ∫ τ in (0)..t, (t * |u τ| - A) ^ 2 = t * (t * B - A ^ 2) := by
      have e : ∀ τ, (t * |u τ| - A) ^ 2 = t ^ 2 * u τ ^ 2 - (2 * t * A) * |u τ| + A ^ 2 := by
        intro τ
        rw [sub_sq, mul_pow, sq_abs]
        ring
      simp_rw [e]
      rw [integral_add ((hu2.const_mul _).sub (hu.abs.const_mul _)) intervalIntegrable_const,
        integral_sub (hu2.const_mul _) (hu.abs.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hA, ← hB]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hnn : 0 ≤ ∫ τ in (0)..t, (t * |u τ| - A) ^ 2 := integral_nonneg ht fun τ _ => sq_nonneg _
    rw [hexp] at hnn
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      simp [hA]
    · nlinarith [(mul_nonneg_iff_of_pos_left hpos).1 hnn]
  calc |drugConcentration M₀ u t| ≤ A := h1
    _ = √(A ^ 2) := (sqrt_sq hA0).symm
    _ ≤ √(t * B) := sqrt_le_sqrt hsq
    _ = √t * √B := sqrt_mul ht B

/-- **Constant infusion.** For every elimination rate `M₀ ≠ 0`, infusion rate `c` and time `t`,
the constant supply `u ≡ c` gives `s(t) = (c / M₀) (1 - e^{-M₀ t})`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem drugConcentration_const {M₀ : ℝ} (hM : M₀ ≠ 0) (c t : ℝ) :
    drugConcentration M₀ (fun _ => c) t = c / M₀ * (1 - exp (-M₀ * t)) := by
  have h := MathlibExt.Biology.Biophysics.CompartmentKinetics.amount_eq_of_ne_zero hM c 0 t
  simp only [MathlibExt.Biology.Biophysics.CompartmentKinetics.amount] at h
  rw [drugConcentration, h]
  ring

/-! ### The therapeutic window -/

/-- **Therapeutic window.** A concentration profile `s` is in the window with ceiling `s₊`, floor
`s₋`, loading time `t₀` and horizon `T` when `s(t) ≤ s₊` for every `t ∈ (0, T)` and `s(t) ≥ s₋`
for every `t ∈ (t₀, T)`. The intervals are open, as in the source's Problem (P); when `t₀ ≥ T` the
floor constraint is empty.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, Problem (P),
https://doi.org/10.48550/arXiv.2407.08345. -/
def InWindow (sPlus sMinus t₀ T : ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, s t ≤ sPlus) ∧ ∀ t ∈ Ioo t₀ T, sMinus ≤ s t

/-- **Loading infusion rate.** The constant supply rate `M₀ s₋ / (1 - e^{-M₀ t₀})` whose
concentration reaches the floor `s₋` exactly at the loading time `t₀`
(`drugConcentration_loadingRate`). With Lean's `x / 0 = 0` it is `0` when `e^{-M₀ t₀} = 1`; in the
model `M₀ > 0` and `t₀ > 0`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def loadingRate (M₀ t₀ sMinus : ℝ) : ℝ :=
  M₀ * sMinus / (1 - exp (-M₀ * t₀))

private theorem one_sub_exp_pos {M₀ t : ℝ} (hM : 0 < M₀) (ht : 0 < t) :
    0 < 1 - exp (-M₀ * t) := by
  have : exp (-M₀ * t) < 1 := exp_lt_one_iff.2 (by nlinarith)
  linarith

/-- **Concentration under the loading infusion.** For `M₀ > 0`, `t₀ > 0`, every floor `s₋` and
time `t`, the constant supply `loadingRate M₀ t₀ s₋` gives
`s(t) = s₋ (1 - e^{-M₀ t}) / (1 - e^{-M₀ t₀})`, so `s(t₀) = s₋`. -/
theorem drugConcentration_loadingRate {M₀ t₀ : ℝ} (hM : 0 < M₀) (ht₀ : 0 < t₀) (sMinus t : ℝ) :
    drugConcentration M₀ (fun _ => loadingRate M₀ t₀ sMinus) t =
      sMinus * ((1 - exp (-M₀ * t)) / (1 - exp (-M₀ * t₀))) := by
  have hd := (one_sub_exp_pos hM ht₀).ne'
  rw [drugConcentration_const hM.ne', loadingRate]
  field_simp

/-- **The window is reachable under the compatibility condition.** Let `M₀ > 0`, `t₀ > 0` and
`s₋ ≥ 0`, and assume the source's condition (6),
`(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊`. Then the concentration of the constant loading
infusion `M₀ s₋ / (1 - e^{-M₀ t₀})` lies in the therapeutic window: `s(t) ≤ s₊` on `(0, T)` and
`s(t) ≥ s₋` on `(t₀, T)`. So some supply meets the window constraint of Problem (P).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 1, condition (6) and the first step
of its proof, https://doi.org/10.48550/arXiv.2407.08345. -/
theorem inWindow_loadingRate {M₀ t₀ T sPlus sMinus : ℝ} (hM : 0 < M₀) (ht₀ : 0 < t₀)
    (hs : 0 ≤ sMinus)
    (h6 : (1 - exp (-M₀ * T)) / (1 - exp (-M₀ * t₀)) * sMinus ≤ sPlus) :
    InWindow sPlus sMinus t₀ T (drugConcentration M₀ (fun _ => loadingRate M₀ t₀ sMinus)) := by
  have hd := one_sub_exp_pos hM ht₀
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [drugConcentration_loadingRate hM ht₀]
    refine le_trans ?_ h6
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hs
    refine div_le_div_of_nonneg_right ?_ hd.le
    have : exp (-M₀ * T) ≤ exp (-M₀ * t) := exp_le_exp.2 (by nlinarith [ht.2])
    linarith
  · rw [drugConcentration_loadingRate hM ht₀]
    refine le_mul_of_one_le_right hs ?_
    rw [one_le_div hd]
    have : exp (-M₀ * t) ≤ exp (-M₀ * t₀) := exp_le_exp.2 (by nlinarith [ht.1])
    linarith

/-- **An inverted window is empty.** If the floor lies above the ceiling, `s₊ < s₋`, and the
floor applies on a nonempty interval, `0 ≤ t₀ < T`, then no concentration profile `s` lies in the
window. For example `s₋ = 2`, `s₊ = 1`, `t₀ = T / 2` asks `s ≤ 1` on `(0, T)` and `s ≥ 2` on
`(T / 2, T)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, Problem (P),
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem not_inWindow_of_lt {sPlus sMinus t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ < T)
    (h : sPlus < sMinus) (s : ℝ → ℝ) : ¬ InWindow sPlus sMinus t₀ T s := by
  rintro ⟨hceil, hfloor⟩
  have hm : (t₀ + T) / 2 ∈ Ioo t₀ T := ⟨by linarith, by linarith⟩
  have h1 := hfloor _ hm
  have h2 := hceil _ ⟨by linarith [hm.1], hm.2⟩
  linarith

/-! ### Penalties -/

/-- **Ceiling penalty.** `f₁(x) = (x - s₊)₊² = (max (x - s₊) 0)²`, which is `0` for `x ≤ s₊` and
`(x - s₊)²` for `x > s₊`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def ceilingPenalty (sPlus x : ℝ) : ℝ :=
  max (x - sPlus) 0 ^ 2

/-- **Floor penalty.** `f₂(x) = (s₋ - x)₊² = (max (s₋ - x) 0)²`, which is `0` for `x ≥ s₋` and
`(x - s₋)²` for `x < s₋`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def floorPenalty (sMinus x : ℝ) : ℝ :=
  max (sMinus - x) 0 ^ 2

theorem ceilingPenalty_nonneg (sPlus x : ℝ) : 0 ≤ ceilingPenalty sPlus x := sq_nonneg _

theorem floorPenalty_nonneg (sMinus x : ℝ) : 0 ≤ floorPenalty sMinus x := sq_nonneg _

/-- **The ceiling penalty vanishes exactly below the ceiling.** For all real `s₊` and `x`,
`f₁(x) = 0 ↔ x ≤ s₊`. -/
theorem ceilingPenalty_eq_zero_iff {sPlus x : ℝ} : ceilingPenalty sPlus x = 0 ↔ x ≤ sPlus := by
  simp [ceilingPenalty]

/-- **The floor penalty vanishes exactly above the floor.** For all real `s₋` and `x`,
`f₂(x) = 0 ↔ s₋ ≤ x`. -/
theorem floorPenalty_eq_zero_iff {sMinus x : ℝ} : floorPenalty sMinus x = 0 ↔ sMinus ≤ x := by
  simp [floorPenalty]

theorem continuous_ceilingPenalty (sPlus : ℝ) : Continuous (ceilingPenalty sPlus) := by
  unfold ceilingPenalty
  fun_prop

theorem continuous_floorPenalty (sMinus : ℝ) : Continuous (floorPenalty sMinus) := by
  unfold floorPenalty
  fun_prop

private theorem hasDerivAt_sq_max_zero (x : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : (fun z : ℝ => max z 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      simp [max_eq_right hz.le]
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases le_total h 0 with hh | hh
    · rw [max_eq_right hh, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left hh]
  · have h : (fun z : ℝ => max z 0 ^ 2) =ᶠ[𝓝 x] fun z => z ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      simp [max_eq_left (le_of_lt hz)]
    rw [max_eq_left hx.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq h

/-- **Derivative of the ceiling penalty.** For all real `s₊` and `x`,
`f₁'(x) = 2 (x - s₊)₊ = 2 max (x - s₊) 0`; `f₁` is continuously differentiable. -/
theorem hasDerivAt_ceilingPenalty (sPlus x : ℝ) :
    HasDerivAt (ceilingPenalty sPlus) (2 * max (x - sPlus) 0) x := by
  have h := (hasDerivAt_sq_max_zero (x - sPlus)).comp x ((hasDerivAt_id x).sub_const sPlus)
  rw [mul_one] at h
  exact h

/-- **Derivative of the floor penalty.** For all real `s₋` and `x`,
`f₂'(x) = -2 (s₋ - x)₊ = -2 max (s₋ - x) 0`; `f₂` is continuously differentiable. -/
theorem hasDerivAt_floorPenalty (sMinus x : ℝ) :
    HasDerivAt (floorPenalty sMinus) (-(2 * max (sMinus - x) 0)) x := by
  have h := (hasDerivAt_sq_max_zero (sMinus - x)).comp x ((hasDerivAt_id x).const_sub sMinus)
  rw [mul_neg_one] at h
  exact h

/-- **Penalty gradient.** The integrand `f₁'(x) + χ(x, t)` of the penalty term in the adjoint
equation, with `f₁'(x) = 2 (x - s₊)₊` (`hasDerivAt_ceilingPenalty`) and
`χ(x, t) = f₂'(x) = -2 (s₋ - x)₊` for `t ≥ t₀` (`hasDerivAt_floorPenalty`) and `χ(x, t) = 0` for
`t < t₀`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (10),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def penaltyGradient (sPlus sMinus t₀ x t : ℝ) : ℝ :=
  2 * max (x - sPlus) 0 + if t₀ ≤ t then -(2 * max (sMinus - x) 0) else 0

/-- **Window penalty functional.** For a concentration profile `s`,
`∫_{(0, T)} f₁(s(t)) dt + ∫_{(t₀, T)} f₂(s(t)) dt` with the ceiling penalty `f₁` and the floor
penalty `f₂`; the second integral is over the empty set when `t₀ ≥ T`. For a profile continuous on
`[0, T]` both integrands are integrable.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def windowPenalty (sPlus sMinus t₀ T : ℝ) (s : ℝ → ℝ) : ℝ :=
  (∫ t in Ioo 0 T, ceilingPenalty sPlus (s t)) + ∫ t in Ioo t₀ T, floorPenalty sMinus (s t)

/-- **The window penalty is nonnegative.** For all parameters and every profile `s`. -/
theorem windowPenalty_nonneg (sPlus sMinus t₀ T : ℝ) (s : ℝ → ℝ) :
    0 ≤ windowPenalty sPlus sMinus t₀ T s :=
  add_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ => ceilingPenalty_nonneg _ _)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => floorPenalty_nonneg _ _)

/-- **The window penalty vanishes on the window.** For all parameters, if `s` lies in the
therapeutic window then its penalty is `0`. -/
theorem windowPenalty_eq_zero_of_inWindow {sPlus sMinus t₀ T : ℝ} {s : ℝ → ℝ}
    (h : InWindow sPlus sMinus t₀ T s) : windowPenalty sPlus sMinus t₀ T s = 0 := by
  unfold windowPenalty
  rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht => ceilingPenalty_eq_zero_iff.2 (h.1 t ht),
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => floorPenalty_eq_zero_iff.2 (h.2 t ht),
    add_zero]

/-- **The window penalty of a continuous profile vanishes exactly on the window.** For a loading
time `t₀ ≥ 0` and a profile `s` continuous on `[0, T]`,
`∫_{(0, T)} f₁(s) + ∫_{(t₀, T)} f₂(s) = 0` if and only if `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on
`(t₀, T)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 3,
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem windowPenalty_eq_zero_iff {sPlus sMinus t₀ T : ℝ} {s : ℝ → ℝ} (ht₀ : 0 ≤ t₀)
    (hs : ContinuousOn s (Icc 0 T)) :
    windowPenalty sPlus sMinus t₀ T s = 0 ↔ InWindow sPlus sMinus t₀ T s := by
  refine ⟨fun h => ?_, windowPenalty_eq_zero_of_inWindow⟩
  have hsub : Ioo t₀ T ⊆ Icc 0 T := fun t ht => ⟨ht₀.trans ht.1.le, ht.2.le⟩
  have hc1 : ContinuousOn (fun t => ceilingPenalty sPlus (s t)) (Icc 0 T) :=
    (continuous_ceilingPenalty sPlus).comp_continuousOn hs
  have hc2 : ContinuousOn (fun t => floorPenalty sMinus (s t)) (Icc 0 T) :=
    (continuous_floorPenalty sMinus).comp_continuousOn hs
  have hi1 : IntegrableOn (fun t => ceilingPenalty sPlus (s t)) (Ioo 0 T) :=
    (hc1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun t => floorPenalty sMinus (s t)) (Ioo t₀ T) :=
    (hc2.integrableOn_compact isCompact_Icc).mono_set hsub
  have h1 : 0 ≤ ∫ t in Ioo 0 T, ceilingPenalty sPlus (s t) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => ceilingPenalty_nonneg _ _
  have h2 : 0 ≤ ∫ t in Ioo t₀ T, floorPenalty sMinus (s t) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => floorPenalty_nonneg _ _
  unfold windowPenalty at h
  have z1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => ceilingPenalty_nonneg _ _) hi1).1 (by linarith)
  have z2 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => floorPenalty_nonneg _ _) hi2).1 (by linarith)
  have q1 := Measure.eqOn_open_of_ae_eq z1 isOpen_Ioo (hc1.mono Ioo_subset_Icc_self)
    continuousOn_const
  have q2 := Measure.eqOn_open_of_ae_eq z2 isOpen_Ioo (hc2.mono hsub) continuousOn_const
  exact ⟨fun t ht => ceilingPenalty_eq_zero_iff.1 (q1 ht),
    fun t ht => floorPenalty_eq_zero_iff.1 (q2 ht)⟩

end Domains.Biology.CancerGenomics.DrugWindowConcentration
