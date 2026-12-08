/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Reynolds equation from the lubrication approximation

The Couette–Poiseuille profile solves the velocity boundary-value problem and gives the
lubrication flux. Conservation of that flux is equivalent to the Reynolds equation, whose
pressure boundary-value problem has a unique solution on the interval.

Source: R. L. Panton, *Incompressible Flow*, 4th edition, Wiley (2013), for the lubrication
approximation.
-/

open Set MeasureTheory
open scoped ContDiff

namespace MathlibExt.Physics

private theorem profile_derivative (a μ U H Y : ℝ) :
    HasDerivAt (fun y : ℝ => a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H))
      (a / (2 * μ) * (2 * Y - H) - U / H) Y := by
  convert (((hasDerivAt_pow 2 Y).sub ((hasDerivAt_id Y).mul_const H)).const_mul
    (a / (2 * μ))).add
    (((hasDerivAt_const Y (1 : ℝ)).sub ((hasDerivAt_id Y).div_const H)).const_mul U)
    using 1 <;> (try ext t) <;> simp [id_eq]; ring

private theorem profile_second_derivative (a μ U H Y : ℝ) :
    deriv (deriv (fun y : ℝ => a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H))) Y =
      a / μ := by
  have hd : deriv (fun y : ℝ => a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H)) =
      fun y => a / (2 * μ) * (2 * y - H) - U / H :=
    funext fun y => (profile_derivative a μ U H y).deriv
  rw [hd]
  have hd2 : HasDerivAt (fun y : ℝ => a / (2 * μ) * (2 * y - H) - U / H)
      (a / (2 * μ) * 2) Y := by
    simpa using ((((hasDerivAt_id Y).const_mul 2).sub_const H).const_mul
      (a / (2 * μ))).sub_const (U / H)
  exact hd2.deriv.trans (by ring)

private theorem profile_flux (a μ U H : ℝ) (hμ : 0 < μ) (hH : 0 < H) :
    ∫ y in (0 : ℝ)..H, (a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H)) =
      -H ^ 3 / (12 * μ) * a + U * H / 2 := by
  have hd (y : ℝ) :
      HasDerivAt (fun t : ℝ => a / (2 * μ) * (t ^ 3 / 3 - t ^ 2 * H / 2) +
        U * (t - t ^ 2 / (2 * H)))
        (a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H)) y := by
    convert ((((hasDerivAt_pow 3 y).div_const 3).sub
      (((hasDerivAt_pow 2 y).mul_const H).div_const 2)).const_mul (a / (2 * μ))).add
      (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (2 * H))).const_mul U)
      using 1 <;> (try ext t) <;> simp [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  field_simp [hμ.ne', hH.ne']
  ring

private theorem profile_unique (a μ U H : ℝ) (hμ : 0 < μ) (hH : 0 < H)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ 2 w (Icc 0 H))
    (hw'' : ∀ y ∈ Ioo 0 H, μ * deriv (deriv w) y = a)
    (hw0 : w 0 = U) (hwH : w H = 0) :
    ∀ y ∈ Icc 0 H, w y = a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H) := by
  let p : ℝ → ℝ := fun y => a / (2 * μ) * (y ^ 2 - y * H) + U * (1 - y / H)
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have hwo : ContDiffOn ℝ 2 w (Ioo 0 H) := hw.mono Ioo_subset_Icc_self
  have hwd : DifferentiableOn ℝ (deriv w) (Ioo 0 H) :=
    (hwo.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hpd : DifferentiableOn ℝ (deriv p) (Ioo 0 H) :=
    (hp.contDiffOn.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo (0 : ℝ) H).isPreconnected
    hwd hpd (fun y hy => by
      change deriv (deriv w) y = deriv (deriv p) y
      rw [profile_second_derivative]
      exact (eq_div_iff hμ.ne').mpr (by simpa [mul_comm] using hw'' y hy))
  have hdf : EqOn (deriv w) (deriv (fun y => p y + k * y)) (Ioo 0 H) := by
    intro y hy
    have hdnew : deriv (fun y => p y + k * y) y = deriv p y + k := by
      simpa using ((hp.differentiable (by norm_num) y).hasDerivAt.fun_add
        ((hasDerivAt_id y).const_mul k)).deriv
    exact (hk hy).trans hdnew.symm
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo (0 : ℝ) H).isPreconnected
    (hwo.differentiableOn (by norm_num)) (by dsimp [p]; fun_prop) hdf
  have heq : EqOn w (fun y => p y + k * y + c) (Icc 0 H) :=
    hc.of_subset_closure hw.continuousOn (by dsimp [p]; fun_prop) Ioo_subset_Icc_self
      (by rw [closure_Ioo hH.ne])
  have hp0 : p 0 = U := by simp [p]
  have hpH : p H = 0 := by simp [p, hH.ne', pow_two]
  have hc0 := heq (left_mem_Icc.mpr hH.le)
  have hcH := heq (right_mem_Icc.mpr hH.le)
  have hc' : c = 0 := by simpa [hw0, hp0] using hc0.symm
  have hk' : k = 0 := by
    have : k * H = 0 := by simpa [hwH, hpH, hc'] using hcH.symm
    exact (mul_eq_zero.mp this).resolve_right hH.ne'
  intro y hy
  simpa [hk', hc', p] using heq hy

private theorem reynolds_conserved {L μ U : ℝ} (hL : 0 < L) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 L)) (P : ℝ → ℝ) (hP : ContDiffOn ℝ 2 P (Icc 0 L)) :
    (∀ x ∈ Icc 0 L, h x ^ 3 * derivWithin P (Icc 0 L) x - 6 * μ * U * h x =
      h 0 ^ 3 * derivWithin P (Icc 0 L) 0 - 6 * μ * U * h 0) ↔
    ∀ x ∈ Icc 0 L,
      derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
        6 * μ * U * derivWithin h (Icc 0 L) x := by
  let F : ℝ → ℝ := fun x => h x ^ 3 * derivWithin P (Icc 0 L) x - 6 * μ * U * h x
  have hu := uniqueDiffOn_Icc hL
  have hW : ContDiffOn ℝ 1 (fun x => h x ^ 3 * derivWithin P (Icc 0 L) x) (Icc 0 L) :=
    ((hh.of_le (by simp)).pow 3).mul (hP.derivWithin hu (by norm_num))
  have hhd : DifferentiableOn ℝ h (Icc 0 L) := hh.differentiableOn (by simp)
  have hFd : DifferentiableOn ℝ F (Icc 0 L) :=
    (hW.differentiableOn (by norm_num)).sub (hhd.const_mul (6 * μ * U))
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) :
      derivWithin F (Icc 0 L) x =
        derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x -
          6 * μ * U * derivWithin h (Icc 0 L) x :=
    (((hW.differentiableOn (by norm_num) x hx).hasDerivWithinAt).sub
      ((hhd x hx).hasDerivWithinAt.const_mul (6 * μ * U))).derivWithin (hu x hx)
  constructor
  · intro hc x hx
    have hz : derivWithin F (Icc 0 L) x = 0 :=
      ((hasDerivWithinAt_const x (Icc 0 L) (F 0)).congr (fun y hy => hc y hy)
        (hc x hx)).derivWithin (hu x hx)
    exact sub_eq_zero.mp ((hd x hx).symm.trans hz)
  · intro hr
    exact constant_of_derivWithin_zero hFd (fun x hx => by
      rw [hd x (Ico_subset_Icc_self hx), hr x (Ico_subset_Icc_self hx), sub_self])

private theorem pressure_gradient {L μ U : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ ∞ h (Icc 0 L))
    (hpos : ∀ x ∈ Icc 0 L, 0 < h x) (P : ℝ → ℝ) (hP : ContDiffOn ℝ 2 P (Icc 0 L))
    (hR : ∀ x ∈ Icc 0 L,
      derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
        6 * μ * U * derivWithin h (Icc 0 L) x) :
    ∃ q : ℝ,
      (∀ x ∈ Icc 0 L, derivWithin P (Icc 0 L) x =
        6 * μ * U / h x ^ 2 - 12 * μ * q / h x ^ 3) ∧
      P L - P 0 = ∫ x in (0 : ℝ)..L,
        (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3) := by
  let q := -(h 0 ^ 3 * derivWithin P (Icc 0 L) 0 - 6 * μ * U * h 0) / (12 * μ)
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) : derivWithin P (Icc 0 L) x =
      6 * μ * U / h x ^ 2 - 12 * μ * q / h x ^ 3 := by
    have he := (reynolds_conserved hL h hh P hP).mpr hR x hx
    dsimp [q]
    field_simp [hμ.ne', (hpos x hx).ne']
    nlinarith [he]
  refine ⟨q, hd, ?_⟩
  rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
    (hP.of_le (by norm_num)) hL.le]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hL.le] at hx
  rw [hd x hx]
  simp [div_eq_mul_inv, inv_pow]

/-- Let `L > 0`, let `h` be a smooth positive function on `[0, L]`, let `μ > 0` and `U : ℝ`, and let
`P` be twice continuously differentiable on `[0, L]`, with derivatives taken within `[0, L]`
(`P'` is `derivWithin P (Icc 0 L)`). In the lubrication approximation of a thin gap `0 < Y < h x`
whose lower wall moves with speed `U` and whose upper wall is at rest, the velocity `u x Y` in each
cross-section is a solution `w` of the two-point problem `μ * w'' Y = P' x` for `0 < Y < h x`,
`w 0 = U`, `w (h x) = 0`, with `w` twice continuously differentiable on `[0, h x]`. Then:

1. for each `x ∈ [0, L]` this problem has exactly one solution, the Couette–Poiseuille profile
   `u x Y = P' x / (2 * μ) * (Y ^ 2 - Y * h x) + U * (1 - Y / h x)`;
2. its flux `q x = ∫ Y in 0..h x, u x Y` equals `-(h x) ^ 3 / (12 * μ) * P' x + U * h x / 2`;
3. `q` is constant on `[0, L]` if and only if `P` solves the Reynolds equation
   `d/dx ((h x) ^ 3 * P' x) = 6 * μ * U * h' x` on `[0, L]`;
4. for given end pressures `P₀` and `P_L` the Reynolds equation has a twice continuously
   differentiable solution `P` with `P 0 = P₀` and `P L = P_L`, unique on `[0, L]` (values of `P`
   outside `[0, L]` play no role), and every such solution has
   `P' x = 6 * μ * U / (h x) ^ 2 - 12 * μ * q / (h x) ^ 3` for some constant `q` satisfying
   `P_L - P₀ = ∫ x in 0..L, (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3)`.

Source: R. L. Panton, *Incompressible Flow*, 4th edition, Wiley (2013), for the lubrication
approximation. -/
public theorem reynolds_lubrication {L μ U : ℝ} (hL : 0 < L) (hμ : 0 < μ) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, 0 < h x) :
    let prof : ℝ → ℝ → ℝ → ℝ := fun P' x Y => P' / (2 * μ) * (Y ^ 2 - Y * h x) + U * (1 - Y / h x)
    let BVP : ℝ → ℝ → (ℝ → ℝ) → Prop := fun P' x w =>
      ContDiffOn ℝ 2 w (Icc 0 (h x)) ∧
        (∀ Y ∈ Ioo 0 (h x), μ * deriv (deriv w) Y = P') ∧ w 0 = U ∧ w (h x) = 0
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) → ∀ x ∈ Icc 0 L,
      BVP (derivWithin P (Icc 0 L) x) x (prof (derivWithin P (Icc 0 L) x) x) ∧
        ∀ w, BVP (derivWithin P (Icc 0 L) x) x w → ∀ Y ∈ Icc 0 (h x),
          w Y = prof (derivWithin P (Icc 0 L) x) x Y) ∧
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) → ∀ x ∈ Icc 0 L,
      ∫ Y in (0 : ℝ)..h x, prof (derivWithin P (Icc 0 L) x) x Y =
        -(h x) ^ 3 / (12 * μ) * derivWithin P (Icc 0 L) x + U * h x / 2) ∧
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) →
      ((∀ x ∈ Icc 0 L, ∫ Y in (0 : ℝ)..h x, prof (derivWithin P (Icc 0 L) x) x Y =
          ∫ Y in (0 : ℝ)..h 0, prof (derivWithin P (Icc 0 L) 0) 0 Y) ↔
        ∀ x ∈ Icc 0 L, derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
          6 * μ * U * derivWithin h (Icc 0 L) x)) ∧
    ∀ P₀ P_L : ℝ,
      let Sol : (ℝ → ℝ) → Prop := fun P => ContDiffOn ℝ 2 P (Icc 0 L) ∧ P 0 = P₀ ∧ P L = P_L ∧
        ∀ x ∈ Icc 0 L, derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
          6 * μ * U * derivWithin h (Icc 0 L) x
      (∃ P, Sol P) ∧ (∀ P P', Sol P → Sol P' → EqOn P P' (Icc 0 L)) ∧ ∀ P, Sol P → ∃ q : ℝ,
        (∀ x ∈ Icc 0 L, derivWithin P (Icc 0 L) x = 6 * μ * U / h x ^ 2 - 12 * μ * q / h x ^ 3) ∧
        P_L - P₀ = ∫ x in (0 : ℝ)..L, (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3)
    := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ x hx
    have hH := hpos x hx
    refine ⟨⟨by fun_prop, ?_, by simp, ?_⟩, ?_⟩
    · intro Y _
      rw [profile_second_derivative]
      exact mul_div_cancel₀ _ hμ.ne'
    · simp [hH.ne', pow_two]
    · intro w hw
      exact profile_unique _ μ U (h x) hμ hH w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  · intro P _ x hx
    exact profile_flux _ μ U (h x) hμ (hpos x hx)
  · intro P hP
    have hc := reynolds_conserved (μ := μ) (U := U) hL h hh P hP
    have hf (x : ℝ) (hx : x ∈ Icc 0 L) :=
      profile_flux (derivWithin P (Icc 0 L) x) μ U (h x) hμ (hpos x hx)
    have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    constructor
    · intro hq
      apply hc.mp
      intro x hx
      have he := hq x hx
      rw [hf x hx, hf 0 h0] at he
      field_simp [hμ.ne'] at he
      nlinarith [he]
    · intro hr x hx
      rw [hf x hx, hf 0 h0]
      have he := hc.mpr hr x hx
      field_simp [hμ.ne']
      nlinarith [he]
  · intro P₀ P_L
    have hu := uniqueDiffOn_Icc hL
    have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    have hi : ContDiffOn ℝ ∞ (fun x => (h x)⁻¹) (Icc 0 L) :=
      hh.inv (fun x hx => (hpos x hx).ne')
    have hi2 : IntervalIntegrable (fun x => (h x)⁻¹ ^ 2) volume 0 L :=
      (hi.continuousOn.pow 2).intervalIntegrable_of_Icc hL.le
    have hi3 : IntervalIntegrable (fun x => (h x)⁻¹ ^ 3) volume 0 L :=
      (hi.continuousOn.pow 3).intervalIntegrable_of_Icc hL.le
    let A := ∫ x in (0 : ℝ)..L, (h x)⁻¹ ^ 2
    let B := ∫ x in (0 : ℝ)..L, (h x)⁻¹ ^ 3
    have hB : 0 < B := intervalIntegral.intervalIntegral_pos_of_pos_on hi3
      (fun x hx => pow_pos (inv_pos.mpr (hpos x (Ioo_subset_Icc_self hx))) 3) hL
    have hI (q : ℝ) :
        ∫ x in (0 : ℝ)..L, (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3) =
          6 * μ * U * A - 12 * μ * q * B := by
      rw [intervalIntegral.integral_sub (hi2.const_mul _) (hi3.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine ⟨?_, ?_, ?_⟩
    · let q := (6 * μ * U * A - (P_L - P₀)) / (12 * μ * B)
      let g : ℝ → ℝ := fun x => 6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3
      let P : ℝ → ℝ := fun x => P₀ + ∫ t in (0 : ℝ)..x, g t
      have hg : ContDiffOn ℝ 1 g (Icc 0 L) :=
        (contDiffOn_const.mul ((hi.of_le (by simp)).pow 2)).sub
          (contDiffOn_const.mul ((hi.of_le (by simp)).pow 3))
      have hD (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivWithinAt P (g x) (Icc 0 L) x := by
        have : Fact (x ∈ Icc 0 L) := ⟨hx⟩
        have hJ : HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, g t) (g x) (Icc 0 L) x :=
          intervalIntegral.integral_hasDerivWithinAt_right
            ((hg.continuousOn.mono (uIcc_subset_Icc h0 hx)).intervalIntegrable)
            (hg.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
            (hg.continuousOn x hx)
        simpa [P] using hJ.const_add P₀
      have hPd : DifferentiableOn ℝ P (Icc 0 L) := fun x hx => (hD x hx).differentiableWithinAt
      have hder (x : ℝ) (hx : x ∈ Icc 0 L) : derivWithin P (Icc 0 L) x = g x :=
        (hD x hx).derivWithin (hu x hx)
      have hPC : ContDiffOn ℝ 2 P (Icc 0 L) :=
        (contDiffOn_succ_iff_derivWithin hu (n := 1)).mpr
          ⟨hPd, by norm_num, hg.congr (fun x hx => hder x hx)⟩
      have hq : ∫ x in (0 : ℝ)..L, g x = P_L - P₀ := by
        rw [hI q]
        dsimp [q]
        field_simp [hμ.ne', hB.ne']
        ring
      refine ⟨P, hPC, by simp [P], ?_, ?_⟩
      · dsimp [P]
        rw [hq]
        ring
      · intro x hx
        have heq : EqOn (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s)
            (fun s => 6 * μ * U * h s - 12 * μ * q) (Icc 0 L) := by
          intro s hs
          change h s ^ 3 * derivWithin P (Icc 0 L) s = 6 * μ * U * h s - 12 * μ * q
          rw [hder s hs]
          dsimp [g]
          field_simp [(hpos s hs).ne']
        rw [derivWithin_congr heq (heq hx)]
        exact (((hh.differentiableOn (by simp) x hx).hasDerivWithinAt.const_mul
          (6 * μ * U)).sub_const (12 * μ * q)).derivWithin (hu x hx)
    · intro P P' hP hP'
      obtain ⟨q, hd, he⟩ := pressure_gradient hL hμ h hh hpos P hP.1 hP.2.2.2
      obtain ⟨q', hd', he'⟩ := pressure_gradient hL hμ h hh hpos P' hP'.1 hP'.2.2.2
      have hq : q = q' := by
        rw [hP.2.1, hP.2.2.1, hI] at he
        rw [hP'.2.1, hP'.2.2.1, hI] at he'
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (12 : ℝ) ≠ 0) hμ.ne')
        apply mul_right_cancel₀ hB.ne'
        linarith only [he, he']
      apply eq_of_derivWithin_eq (hP.1.differentiableOn (by norm_num))
        (hP'.1.differentiableOn (by norm_num))
      · intro x hx
        rw [hd x (Ico_subset_Icc_self hx), hd' x (Ico_subset_Icc_self hx), hq]
      · exact hP.2.1.trans hP'.2.1.symm
    · intro P hP
      obtain ⟨q, hd, he⟩ := pressure_gradient hL hμ h hh hpos P hP.1 hP.2.2.2
      exact ⟨q, hd, by simpa [hP.2.1, hP.2.2.1] using he⟩

end MathlibExt.Physics
