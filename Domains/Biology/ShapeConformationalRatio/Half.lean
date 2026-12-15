/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Conv
public import Domains.Biology.ShapeConformationalRatio.Estimator

/-! # The mixture density at `p = 1/2`

With `W = 2x`, the density is `2 A(W)` where `A = w ∗ g` is the convolution of the exponential
density with the GEV density, and the `p`-derivative is `4 Ψ'(W)` for `Ψ = W A - 2 B`,
`B = (s w) ∗ g`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore
open Domains.Biology.ShapeConformationalRatio.Conv
open WantedExt.Biology.ShapeConformationalRatioWanted

/- The exponential rate. -/
abbrev lam0 : ℝ := 1.46797
/- The GEV shape. -/
abbrev xi0 : ℝ := 0.762581
/- The GEV scale. -/
abbrev sg0 : ℝ := 0.0492536
/- The GEV location. -/
abbrev mu0 : ℝ := 0.0395857

/- The GEV density. -/
def gg (x : ℝ) : ℝ := gev xi0 sg0 mu0 x
/- Its derivative. -/
def gg' (x : ℝ) : ℝ := gev' xi0 sg0 mu0 x

/- `A = w ∗ g`. -/
def Aw (W : ℝ) : ℝ := cv0 lam0 gg W
/- `B = (s w) ∗ g`. -/
def Bw (W : ℝ) : ℝ := cv1 lam0 gg W
/- The GEV distribution function. -/
def Gc (W : ℝ) : ℝ := gcdf xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0))
/- The distribution function of the half-sum (in the variable `W = 2x`). -/
def Pw (W : ℝ) : ℝ := Gc W - Aw W / lam0
/- `Ψ = W A - 2 B`. -/
def Psi (W : ℝ) : ℝ := W * Aw W - 2 * Bw W
/- The derivative of `Ψ`. -/
def Psi' (W : ℝ) : ℝ := lam0 * W * gg W - (1 + lam0 * W) * Aw W + 2 * lam0 * Bw W

theorem hasDerivAt_gcdf {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    HasDerivAt (gcdf ξ) ((1 / ξ) * gc ξ t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := gcdf ξ) (g := fun t => (1 / ξ) * gc ξ t)
    ?_ ?_ ?_ t
  · intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have : gcdf ξ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with u hu
        simp [gcdf, not_lt.2 (le_of_lt hu)]
      rw [gc_of_nonpos ξ h.le, mul_zero]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this
    · exact hasDerivAt_gcdf_pos hξ h
  · exact continuousAt_zero_of_tendsto (by simp [gcdf]) (fun t ht => by simp [gcdf, not_lt.2 ht])
      (tendsto_gcdf_nhdsGT hξ)
  · exact continuousAt_const.mul (hasDerivAt_gc hξ 0).continuousAt

theorem hasDerivAt_gg (x : ℝ) : HasDerivAt gg (gg' x) x := hasDerivAt_gev (by norm_num) x

theorem abs_gg_le (x : ℝ) : |gg x| ≤ 25 / sg0 :=
  abs_gev_le (by norm_num) (by norm_num) (by norm_num) x

theorem abs_gg'_le (x : ℝ) :
    |gg' x| ≤ 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0))) :=
  abs_gev'_le (by norm_num) (by norm_num) (by norm_num) x


theorem hasDerivAt_Gc (W : ℝ) : HasDerivAt Gc (gg W) W := by
  have h := hasDerivAt_gcdf (ξ := xi0) (by norm_num) (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0))
  have hin : HasDerivAt (fun W : ℝ => xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) (xi0 / sg0) W :=
    (((hasDerivAt_id' W).const_mul (xi0 / sg0)).add_const _).congr_deriv (by ring)
  have := h.comp W hin
  have e : 1 / xi0 * gc xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) * (xi0 / sg0) =
      1 / sg0 * gc xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) := by field_simp
  exact this.congr_deriv e

theorem hasDerivAt_Aw (W : ℝ) : HasDerivAt Aw (lam0 * (gg W - Aw W)) W := by
  have h := hasDerivAt_cv0 (lam := lam0) (k := gg) (k' := gg') (C := 25 / sg0)
    (C' := 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hasDerivAt_gg abs_gg_le abs_gg'_le W
  rw [cv0_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W] at h
  unfold Aw
  convert h using 1; ring

theorem hasDerivAt_Bw (W : ℝ) : HasDerivAt Bw (Aw W - lam0 * Bw W) W := by
  have h := hasDerivAt_cv1 (lam := lam0) (k := gg) (k' := gg') (C := 25 / sg0)
    (C' := 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hasDerivAt_gg abs_gg_le abs_gg'_le W
  rw [cv1_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W] at h
  exact h

theorem hasDerivAt_Pw (W : ℝ) : HasDerivAt Pw (Aw W) W := by
  have h := (hasDerivAt_Gc W).sub ((hasDerivAt_Aw W).div_const lam0)
  unfold Pw
  convert h using 1
  field_simp; ring

theorem hasDerivAt_Psi (W : ℝ) : HasDerivAt Psi (Psi' W) W := by
  have h := ((hasDerivAt_id' W).mul (hasDerivAt_Aw W)).sub ((hasDerivAt_Bw W).const_mul 2)
  unfold Psi Psi'
  convert h using 1
  ring


theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem shapeDensity_half (x : ℝ) : shapeDensity (1 / 2) x = 2 * Aw (2 * x) := by
  rw [shapeDensity_eq_fam half_mem x]
  unfold fam Hq Aw cv0 gg
  rw [← integral_const_mul]
  congr 1; funext s
  have e : (x - 1 / 2 * s) / (1 - 1 / 2) = 2 * x - s := by ring
  rw [e]; ring

theorem deriv_shapeDensity_half (x : ℝ) :
    deriv (fun q => shapeDensity q x) (1 / 2) = 4 * Psi' (2 * x) := by
  rw [deriv_shapeDensity half_mem x]
  set W := 2 * x with hW
  have i0 := integrable_cv0 (lam := lam0) (k := gg) (C := 25 / sg0) (by norm_num)
    (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le W
  have i1 := integrable_cv0 (lam := lam0) (k := gg') (C := 1 / sg0 * (xi0 / sg0) *
    (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    (measurable_deriv_of_hasDerivAt hasDerivAt_gg) abs_gg'_le W
  have i2 := integrable_cv1 (lam := lam0) (k := gg') (C := 1 / sg0 * (xi0 / sg0) *
    (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    (measurable_deriv_of_hasDerivAt hasDerivAt_gg) abs_gg'_le W
  have key : fam' lam0 xi0 sg0 mu0 (1 / 2) x =
      4 * (W * cv0 lam0 gg' W - 2 * cv1 lam0 gg' W + cv0 lam0 gg W) := by
    unfold fam' Hq' cv0 cv1 gg gg'
    have e : ∀ s : ℝ, exponentialPDFReal lam0 s *
        ((gev' xi0 sg0 mu0 ((x - 1 / 2 * s) / (1 - 1 / 2)) *
          ((x - 1 / 2 * s) / (1 - 1 / 2) - s) + gev xi0 sg0 mu0 ((x - 1 / 2 * s) / (1 - 1 / 2))) /
          (1 - 1 / 2) ^ 2) =
        4 * (W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) -
          2 * (exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s))) +
          exponentialPDFReal lam0 s * gev xi0 sg0 mu0 (W - s)) := fun s => by
      have e1 : (x - 1 / 2 * s) / (1 - 1 / 2) = W - s := by rw [hW]; ring
      rw [e1]; ring
    simp_rw [e]
    rw [integral_const_mul]
    congr 1
    have h0 : Integrable (fun s => exponentialPDFReal lam0 s * gev xi0 sg0 mu0 (W - s)) := i0
    have h1 : Integrable (fun s => exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) := i1
    have h2 : Integrable (fun s => exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s))) := i2
    have h1' : Integrable (fun s => W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s))) :=
      h1.const_mul W
    have h2' : Integrable (fun s => 2 * (exponentialPDFReal lam0 s *
        (s * gev' xi0 sg0 mu0 (W - s)))) := h2.const_mul 2
    have h12 : Integrable (fun s => W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) -
        2 * (exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s)))) := h1'.sub h2'
    rw [integral_add h12 h0, integral_sub h1' h2', integral_const_mul, integral_const_mul]
  rw [key, cv0_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W,
    cv1_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W]
  unfold Psi' Aw Bw
  ring

end Domains.Biology.ShapeConformationalRatio.Half
