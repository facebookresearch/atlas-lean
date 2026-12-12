/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.LaneEmden.Index3.Volterra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra and classical forms of the index-three Lane–Emden equation

A continuous solution of the Volterra equation on `[0, b]`, `b > 0`, is a classical solution of
`θ'' + (2/x) θ' + θ³ = 0` with `θ(0) = 1` and `θ'(0⁺) = 0`, and conversely.

## i. Overview

For `θ` continuous on `[0, b]` put `B(x) = ∫₀ˣ s² θ(s)³ ds`,

  `D1 θ x = -B(x) / x²`,   `D2 θ x = -θ(x)³ + 2 B(x) / x³`.

For a Volterra solution (`LaneEmden3.IsSol b θ`), `D1 θ` and `D2 θ` are the first and
second derivatives of `θ` on the open interval `(0, b)`, and the pair satisfies the
Lane–Emden equation there. Conversely, a classical solution normalized at the centre
solves the Volterra equation. Derivatives are two-sided on `(0, b)`; at the centre only
the right derivative is used.

## ii. Key results

- `LaneEmden3.sol_to_normClassical` : a Volterra solution on `[0, b]`, `b > 0`, is a
  normalized classical solution with derivatives `D1 θ`, `D2 θ`.
- `LaneEmden3.std_to_sol`, `LaneEmden3.normClassical_to_sol` : a normalized classical
  solution solves the Volterra equation.
- `LaneEmden3.classical_unique` : normalized classical solutions on `[0, b]` agree there.
- `LaneEmden3.local_classical_exists_unique` : a normalized classical solution exists on
  `[0, 1/2]` and is unique there.

## iii. Table of contents

- A. The candidate derivatives
- B. From the Volterra equation to the differential equation
- C. From the differential equation to the Volterra equation
- D. Normalized classical solutions

## iv. References

- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of
  Chicago Press (1939), Chapter IV: the Lane–Emden equation and its regular solution.
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University
  (2011), §4.1: polytropic models and the Lane–Emden equation.

The equation and its central conditions are taken from these sources; the arguments
below are written for this library.
-/

@[expose] public section

open MeasureTheory intervalIntegral Set Filter Topology

namespace LaneEmden3

/-!

## A. The candidate derivatives

-/

/-- `Aint θ x = ∫₀ˣ s θ(s)³ ds`. -/
noncomputable def Aint (θ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, s * θ s ^ 3

/-- `Bint θ x = ∫₀ˣ s² θ(s)³ ds`, the mass integral in Lane–Emden variables. -/
noncomputable def Bint (θ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ 3

/-- Candidate first derivative `D1 θ x = -Bint θ x / x²`. -/
noncomputable def D1 (θ : ℝ → ℝ) (x : ℝ) : ℝ := -(Bint θ x / x ^ 2)

/-- Candidate second derivative `D2 θ x = -θ(x)³ + 2 Bint θ x / x³`. -/
noncomputable def D2 (θ : ℝ → ℝ) (x : ℝ) : ℝ := -(θ x ^ 3) + 2 * Bint θ x / x ^ 3

private lemma T_repr {b : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b)) :
    ∀ y ∈ Icc (0 : ℝ) b, T θ y = 1 - (Aint θ y - y⁻¹ * Bint θ y) := by
  have hg1 : ContinuousOn (fun s => s * θ s ^ 3) (Icc 0 b) := continuousOn_id.mul (hθ.pow 3)
  have hg2 : ContinuousOn (fun s => s ^ 2 * θ s ^ 3) (Icc 0 b) :=
    (continuousOn_id.pow 2).mul (hθ.pow 3)
  intro y hy
  unfold T Aint Bint
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hg1.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    (((hg2.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1).const_mul _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [K]
  ring

private lemma prim_hasDerivAt {b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, g s) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))

private lemma Aint_hasDerivAt {b : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt (Aint θ) (x * θ x ^ 3) x := by
  unfold Aint
  exact prim_hasDerivAt (g := fun s => s * θ s ^ 3) (continuousOn_id.mul (hθ.pow 3)) hx

private lemma Bint_hasDerivAt {b : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt (Bint θ) (x ^ 2 * θ x ^ 3) x := by
  unfold Bint
  exact prim_hasDerivAt (g := fun s => s ^ 2 * θ s ^ 3)
    ((continuousOn_id.pow 2).mul (hθ.pow 3)) hx

private lemma Bint_abs_le {b M : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b))
    (hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) b) :
    |Bint θ x| ≤ M ^ 3 * x ^ 3 / 3 := by
  have hint : IntervalIntegrable (fun s => s ^ 2 * θ s ^ 3) volume 0 x :=
    (((continuousOn_id.pow 2).mul (hθ.pow 3)).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  unfold Bint
  calc |∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ 3|
      ≤ ∫ s in (0 : ℝ)..x, |s ^ 2 * θ s ^ 3| := abs_integral_le_integral_abs hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, M ^ 3 * s ^ 2 := by
        apply integral_mono_on hx.1 hint.abs
        · apply Continuous.intervalIntegrable; fun_prop
        intro s hs
        rw [abs_mul, abs_of_nonneg (sq_nonneg s), mul_comm, abs_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hM s ⟨hs.1, hs.2.trans hx.2⟩) 3) (sq_nonneg s)
    _ = M ^ 3 * x ^ 3 / 3 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        ring

/-- For `θ` continuous on `[0, b]`, `T θ` has derivative `D1 θ x` at every `x ∈ (0, b)`. -/
lemma T_hasDerivAt {b : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt (T θ) (D1 θ x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hF := (hasDerivAt_const x (1 : ℝ)).sub
    ((Aint_hasDerivAt hθ hx).sub ((hasDerivAt_inv hx0).mul (Bint_hasDerivAt hθ hx)))
  have hev : T θ =ᶠ[𝓝 x] fun y => 1 - (Aint θ y - y⁻¹ * Bint θ y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using T_repr hθ y hy
  refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold D1
  field_simp
  ring

/-!

## B. From the Volterra equation to the differential equation

-/

/-- A solution on `[0, b]` with `b ≥ 0` takes the central value `θ 0 = 1`. -/
lemma sol_center {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) (hb : 0 ≤ b) : θ 0 = 1 := by
  rw [hs.2 0 ⟨le_rfl, hb⟩]; simp [T]

/-- A solution on `[0, b]` has derivative `D1 θ x` at every `x ∈ (0, b)`. -/
lemma sol_hasDerivAt {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) b) :
    HasDerivAt θ (D1 θ x) x :=
  (T_hasDerivAt hs.1 hx).congr_of_eventuallyEq
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hs.2 y hy)

/-- Divergence form `(x² θ')' = -x² θ³`: for a solution on `[0, b]`, `x ↦ x² D1 θ x` has
derivative `-(x² θ(x)³)` at every `x ∈ (0, b)`. -/
lemma sol_div_form {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) b) :
    HasDerivAt (fun y => y ^ 2 * D1 θ y) (-(x ^ 2 * θ x ^ 3)) x := by
  refine (Bint_hasDerivAt hs.1 hx).neg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx.1.ne'] with y hy
  rw [Pi.neg_apply]
  unfold D1
  field_simp

/-- For a solution on `[0, b]`, `D1 θ` has derivative `D2 θ x` at every `x ∈ (0, b)`. -/
lemma sol_D1_hasDerivAt {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt (D1 θ) (D2 θ x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h := ((Bint_hasDerivAt hs.1 hx).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)).neg
  refine h.congr_deriv ?_
  unfold D2
  norm_num
  field_simp
  ring

/-- The candidate derivatives satisfy `D2 θ x + (2/x) D1 θ x + θ(x)³ = 0` at every
`x ≠ 0`, for any `θ`. This is an algebraic identity in `Bint θ x`. -/
lemma D2_add_two_div_mul_D1_add_pow_three_eq_zero (θ : ℝ → ℝ) {x : ℝ} (hx0 : x ≠ 0) :
    D2 θ x + 2 / x * D1 θ x + θ x ^ 3 = 0 := by
  unfold D1 D2
  field_simp
  ring

/-- If `|θ| ≤ M` on `[0, b]` for a solution `θ`, then `|D1 θ x| ≤ M³ x / 3` for
`0 < x ≤ b`. -/
lemma sol_D1_bound {b M : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ)
    (hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ M) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) b) :
    |D1 θ x| ≤ M ^ 3 * x / 3 := by
  have hB := Bint_abs_le hs.1 hM ⟨hx.1.le, hx.2⟩
  have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
  unfold D1
  rw [abs_neg, abs_div, abs_of_pos hx2, div_le_iff₀ hx2]
  calc |Bint θ x| ≤ M ^ 3 * x ^ 3 / 3 := hB
    _ = M ^ 3 * x / 3 * x ^ 2 := by ring

/-- For a solution on `[0, b]` with `b > 0`, `D1 θ x → 0` as `x → 0⁺`. -/
lemma sol_D1_tendsto {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) (hb : 0 < b) :
    Tendsto (D1 θ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.1
  have hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ C := fun x hx => Real.norm_eq_abs _ ▸ hC x hx
  have hl : Tendsto (fun y : ℝ => C ^ 3 * y / 3) (𝓝[>] 0) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun y : ℝ => C ^ 3 * y / 3).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  apply squeeze_zero_norm' _ hl
  filter_upwards [Ioo_mem_nhdsGT hb] with y hy
  rw [Real.norm_eq_abs]
  exact sol_D1_bound hs hM ⟨hy.1, hy.2.le⟩

/-- For a solution on `[0, b]` with `b > 0`, the right derivative of `θ` at the centre is
`0`. -/
lemma sol_rightDeriv_zero {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) (hb : 0 < b) :
    HasDerivWithinAt θ 0 (Ici 0) 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.1
  have hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ C := fun x hx => Real.norm_eq_abs _ ▸ hC x hx
  have h0 := sol_center hs hb.le
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext y
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  have hl : Tendsto (fun y : ℝ => C ^ 3 * y / 6) (𝓝[>] 0) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun y : ℝ => C ^ 3 * y / 6).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  apply squeeze_zero_norm' _ hl
  filter_upwards [Ioo_mem_nhdsGT hb] with y hy
  have hyb : y ∈ Icc (0 : ℝ) b := ⟨hy.1.le, hy.2.le⟩
  have hT := T_sub_one_bound hs.1 hM hyb
  rw [← hs.2 y hyb] at hT
  rw [slope_def_field, h0, Real.norm_eq_abs, sub_zero, abs_div, abs_of_pos hy.1,
    div_le_iff₀ hy.1]
  calc |θ y - 1| ≤ C ^ 3 * y ^ 2 / 6 := hT
    _ = C ^ 3 * y / 6 * y := by ring

/-!

## C. From the differential equation to the Volterra equation

-/

/-- Let `θ` be continuous on `[0, b]` with `θ 0 = 1`, derivative `θ'` on `(0, b)`,
`(x² θ')' = -x² θ³` on `(0, b)` and `θ' x → 0` as `x → 0⁺`. Then `θ` solves the Volterra
equation on `[0, b]`. -/
lemma div_form_to_sol {b : ℝ} {θ θ' : ℝ → ℝ} (hc : ContinuousOn θ (Icc 0 b)) (h0 : θ 0 = 1)
    (hd : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt θ (θ' x) x)
    (hu : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt (fun y => y ^ 2 * θ' y) (-(x ^ 2 * θ x ^ 3)) x)
    (hlim : Tendsto θ' (𝓝[>] 0) (𝓝 0)) : IsSol b θ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ C := fun x hx => Real.norm_eq_abs _ ▸ hC x hx
  -- Step 1: `x² θ'(x) + B(x) = 0` on `(0,b)`.
  have hw : ∀ x ∈ Ioo (0 : ℝ) b, x ^ 2 * θ' x + Bint θ x = 0 := by
    intro x hx
    set w : ℝ → ℝ := fun y => y ^ 2 * θ' y + Bint θ y with hw_def
    have hw0 : w 0 = 0 := by simp [w, Bint]
    have hwd : ∀ y ∈ Ioo (0 : ℝ) x, HasDerivAt w ((fun _ => (0 : ℝ)) y) y := by
      intro y hy
      have hy' : y ∈ Ioo (0 : ℝ) b := ⟨hy.1, hy.2.trans hx.2⟩
      exact ((hu y hy').add (Bint_hasDerivAt hc hy')).congr_deriv (by ring)
    have hwc : ContinuousOn w (Icc 0 x) := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with h | h
      · subst h
        rw [continuousWithinAt_Icc_iff_Ici hx.1, ← continuousWithinAt_Ioi_iff_Ici,
          ContinuousWithinAt, hw0]
        have h1 : Tendsto (fun y : ℝ => y ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using this
        have h2 : Tendsto (fun y => Bint θ y) (𝓝[>] 0) (𝓝 0) := by
          have hl : Tendsto (fun y : ℝ => C ^ 3 * y ^ 3 / 3) (𝓝[>] 0) (𝓝 0) := by
            have := ((by fun_prop : Continuous fun y : ℝ => C ^ 3 * y ^ 3 / 3).tendsto
              (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            simpa using this
          apply squeeze_zero_norm' _ hl
          filter_upwards [Ioo_mem_nhdsGT (hx.1.trans hx.2)] with y hy
          rw [Real.norm_eq_abs]
          exact Bint_abs_le hc hM ⟨hy.1.le, hy.2.le⟩
        simpa using (h1.mul hlim).add h2
      · have hy' : y ∈ Ioo (0 : ℝ) b := ⟨h, hy.2.trans_lt hx.2⟩
        exact ((hu y hy').add (Bint_hasDerivAt hc hy')).continuousAt.continuousWithinAt
    obtain ⟨c, _, hcw⟩ := exists_hasDerivAt_eq_slope w (fun _ => (0 : ℝ)) hx.1 hwc hwd
    have h' : (w x - w 0) / (x - 0) = 0 := hcw.symm
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · rw [hw0, sub_zero] at h'; exact h'
    · linarith [hx.1]
  -- Step 2: `θ' = D1 θ` on `(0,b)`.
  have hθ' : ∀ x ∈ Ioo (0 : ℝ) b, θ' x = D1 θ x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have := hw x hx
    unfold D1
    field_simp
    linear_combination this
  -- Step 3: `θ - Tθ` has zero derivative on `(0,b)` and vanishes at `0`.
  refine ⟨hc, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with h | hpos
  · subst h; simp [T, h0]
  · set v : ℝ → ℝ := fun y => θ y - T θ y with hv_def
    have hvc : ContinuousOn v (Icc 0 x) :=
      (hc.sub (T_continuousOn hc)).mono (Icc_subset_Icc le_rfl hx.2)
    have hvd : ∀ y ∈ Ioo (0 : ℝ) x, HasDerivAt v ((fun _ => (0 : ℝ)) y) y := by
      intro y hy
      have hy' : y ∈ Ioo (0 : ℝ) b := ⟨hy.1, hy.2.trans_le hx.2⟩
      exact ((hd y hy').sub (T_hasDerivAt hc hy')).congr_deriv (by rw [hθ' y hy', sub_self])
    obtain ⟨c, _, hcv⟩ := exists_hasDerivAt_eq_slope v (fun _ => (0 : ℝ)) hpos hvc hvd
    have hv0 : v 0 = 0 := by simp [v, T, h0]
    have h' : (v x - v 0) / (x - 0) = 0 := hcv.symm
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · rw [hv0, sub_zero] at h'
      simp only [v] at h'
      linarith
    · linarith

/-- At `x ≠ 0`, `θ'' + (2/x) θ' + θ³ = 0` gives the divergence form
`(x² θ')' = -x² θ³`. -/
lemma std_to_div {θ θ' θ'' : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) (h1 : HasDerivAt θ' (θ'' x) x)
    (hode : θ'' x + 2 / x * θ' x + θ x ^ 3 = 0) :
    HasDerivAt (fun y => y ^ 2 * θ' y) (-(x ^ 2 * θ x ^ 3)) x := by
  refine ((hasDerivAt_pow 2 x).mul h1).congr_deriv ?_
  have h3 : θ x ^ 3 = -(θ'' x + 2 / x * θ' x) := by linarith
  rw [h3]
  norm_num
  field_simp
  ring

/-- Let `θ` be continuous on `[0, b]` with `θ 0 = 1`, twice differentiable on `(0, b)`
with `θ'' + (2/x) θ' + θ³ = 0` there and `θ' x → 0` as `x → 0⁺`. Then `θ` solves the
Volterra equation on `[0, b]`. -/
lemma std_to_sol {b : ℝ} {θ θ' θ'' : ℝ → ℝ} (hc : ContinuousOn θ (Icc 0 b)) (h0 : θ 0 = 1)
    (hd : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt θ (θ' x) x)
    (hd2 : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt θ' (θ'' x) x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) b, θ'' x + 2 / x * θ' x + θ x ^ 3 = 0)
    (hlim : Tendsto θ' (𝓝[>] 0) (𝓝 0)) : IsSol b θ :=
  div_form_to_sol hc h0 hd (fun x hx => std_to_div hx.1.ne' (hd2 x hx) (hode x hx)) hlim

/-!

## D. Normalized classical solutions

-/

/-- A normalized classical solution on `[0, b]` with derivatives `θ'` and `θ''`: `θ` is
continuous on `[0, b]` with `θ 0 = 1`, `θ' = dθ/dx` and `θ'' = dθ'/dx` on `(0, b)`, the
equation `θ'' + (2/x) θ' + θ³ = 0` holds on `(0, b)`, and `θ' x → 0` as `x → 0⁺`.
The predicate is meaningful for `b > 0`: with `b = 0` the derivative and equation clauses
hold vacuously and do not express the derivative at the center. -/
def IsNormClassical (b : ℝ) (θ θ' θ'' : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc 0 b) ∧ θ 0 = 1 ∧
    (∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt θ (θ' x) x) ∧
    (∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt θ' (θ'' x) x) ∧
    (∀ x ∈ Ioo (0 : ℝ) b, θ'' x + 2 / x * θ' x + θ x ^ 3 = 0) ∧
    Tendsto θ' (𝓝[>] 0) (𝓝 0)

/-- A normalized classical solution on `[0, b]` solves the Volterra equation there. -/
lemma normClassical_to_sol {b : ℝ} {θ θ' θ'' : ℝ → ℝ} (h : IsNormClassical b θ θ' θ'') :
    IsSol b θ :=
  std_to_sol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- A Volterra solution on `[0, b]` with `b > 0` is a normalized classical solution with
derivatives `D1 θ` and `D2 θ`. -/
lemma sol_to_normClassical {b : ℝ} {θ : ℝ → ℝ} (hs : IsSol b θ) (hb : 0 < b) :
    IsNormClassical b θ (D1 θ) (D2 θ) :=
  ⟨hs.1, sol_center hs hb.le, fun _ hx => sol_hasDerivAt hs hx,
    fun _ hx => sol_D1_hasDerivAt hs hx,
    fun _ hx => D2_add_two_div_mul_D1_add_pow_three_eq_zero θ hx.1.ne', sol_D1_tendsto hs hb⟩

/-- **Uniqueness of the regular solution.** Two normalized classical solutions on `[0, b]`
agree on `[0, b]`, for every `b`. -/
theorem classical_unique {b : ℝ} {θ₁ θ₁' θ₁'' θ₂ θ₂' θ₂'' : ℝ → ℝ}
    (h₁ : IsNormClassical b θ₁ θ₁' θ₁'') (h₂ : IsNormClassical b θ₂ θ₂' θ₂'') :
    ∀ x ∈ Icc (0 : ℝ) b, θ₁ x = θ₂ x :=
  sol_unique (normClassical_to_sol h₁) (normClassical_to_sol h₂)

/-- **Local existence and uniqueness of the regular solution.** There is a normalized
classical solution `θ` on `[0, 1/2]` with derivatives `D1 θ`, `D2 θ`, right derivative `0`
at the centre and `|D1 θ x| ≤ 8x/3` for `0 < x ≤ 1/2`; every normalized classical solution
on `[0, 1/2]` equals it there. -/
theorem local_classical_exists_unique :
    ∃ θ : ℝ → ℝ, IsNormClassical (1 / 2) θ (D1 θ) (D2 θ) ∧
      HasDerivWithinAt θ 0 (Ici 0) 0 ∧
      (∀ x ∈ Ioc (0 : ℝ) (1 / 2), |D1 θ x| ≤ 8 * x / 3) ∧
      ∀ θ₂ θ₂' θ₂'' : ℝ → ℝ, IsNormClassical (1 / 2) θ₂ θ₂' θ₂'' →
        ∀ x ∈ Icc (0 : ℝ) (1 / 2), θ₂ x = θ x := by
  obtain ⟨θ, hs, hb⟩ := exists_local_sol
  have hn := sol_to_normClassical hs (by norm_num)
  refine ⟨θ, hn, sol_rightDeriv_zero hs (by norm_num), fun x hx => ?_,
    fun θ₂ θ₂' θ₂'' h₂ => classical_unique h₂ hn⟩
  calc |D1 θ x| ≤ 2 ^ 3 * x / 3 := sol_D1_bound hs hb hx
    _ = 8 * x / 3 := by ring

end LaneEmden3

end
