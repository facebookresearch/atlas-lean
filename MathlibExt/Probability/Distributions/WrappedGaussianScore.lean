/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.WrappedGaussian
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Directional score of a wrapped Gaussian

Completing the square controls every exponential tilt of the winding distribution. In particular,
the tilts at `±2` dominate the derivatives near zero; no compact truncation of the lattice is used.
-/

@[expose] public section

open Matrix WithLp Real

namespace ProbabilityTheory.AngularGaussian

variable {p : ℕ}

private theorem deriv_exponential_tilt {ι : Type*} {a c : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : ∀ s : ℝ, Summable fun k => a k * exp (s * c k)) :
    HasDerivAt (fun s : ℝ => ∑' k, a k * exp (s * c k)) (∑' k, a k * c k) 0 := by
  let B := fun k => a k * exp (2 * c k) + a k * exp (-2 * c k)
  have hB : Summable B := (hs 2).add (hs (-2))
  have hder (k : ι) (s : ℝ) : HasDerivAt (fun r : ℝ => a k * exp (r * c k))
      (a k * (exp (s * c k) * c k)) s := by
    simpa using ((((hasDerivAt_id s).mul_const (c k)).exp).const_mul (a k))
  have hb (k : ι) (s : ℝ) (h : s ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖a k * (exp (s * c k) * c k)‖ ≤ B k := by
    have hs' : |s| ≤ 1 := abs_le.mpr ⟨h.1.le, h.2.le⟩
    have he : s * c k ≤ |c k| := (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hs' (abs_nonneg (c k)))
    have hce : |c k| ≤ exp |c k| := by linarith [Real.add_one_le_exp |c k|]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha k), abs_mul, abs_exp]
    change _ ≤ a k * exp (2 * c k) + a k * exp (-2 * c k)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ha k)
    calc exp (s * c k) * |c k| ≤ exp |c k| * exp |c k| :=
            mul_le_mul (exp_le_exp.mpr he) hce (abs_nonneg _) (exp_pos _).le
      _ = exp (2 * |c k|) := by rw [← exp_add, two_mul]
      _ ≤ _ := by
        rcases le_or_gt 0 (c k) with hc | hc
        · rw [abs_of_nonneg hc]; linarith [exp_pos (-2 * c k)]
        · rw [abs_of_neg hc, show 2 * -c k = -2 * c k by ring]
          linarith [exp_pos (2 * c k)]
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  simpa using hasDerivAt_tsum_of_isPreconnected hB isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun k s _ => hder k s) hb h0 (hs 0) h0

/-- For positive definite covariance `C`, real mean `μ`, lift `x` and any real direction `v`,
the derivative at `s=0` of `log fWN(x+sv)` is the winding-weighted mean of the Euclidean
Gaussian directional scores `-vᵀ C⁻¹(x+2πk-μ)`.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, equations (6) and (8);
the directional derivative is derived here from the Gaussian lattice series. -/
theorem hasDerivAt_log_wrappedNormalDensity (μ x v : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) : HasDerivAt (fun s : ℝ => log (wrappedNormalDensity μ C (x + s • v)))
      (∑' k, windingWeight μ C x k * (-(v ⬝ᵥ C⁻¹ *ᵥ (liftAngle x k - μ)))) 0 := by
  let a := fun k => MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x k))
  let c := fun k => -(v ⬝ᵥ C⁻¹ *ᵥ (liftAngle x k - μ))
  let d := v ⬝ᵥ C⁻¹ *ᵥ v
  let e := fun s : ℝ => exp (-(s ^ 2 * d) / 2)
  have ht : C⁻¹ᵀ = C⁻¹ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hC.inv.1.eq
  have htilt (s : ℝ) (k : Fin p → ℤ) :
      MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle (x + s • v) k)) =
        a k * exp (s * c k) * e s := by
    let z := liftAngle x k - μ
    have hv : liftAngle (x + s • v) k - μ = z + s • v := by
      dsimp [z, liftAngle]; abel
    have hsym : z ⬝ᵥ C⁻¹ *ᵥ v = v ⬝ᵥ C⁻¹ *ᵥ z := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
    change _ * exp (-((liftAngle (x + s • v) k - μ) ⬝ᵥ C⁻¹ *ᵥ (liftAngle (x + s • v) k - μ)) / 2) =
      (_ * exp (-(z ⬝ᵥ C⁻¹ *ᵥ z) / 2)) * exp (s * (-(v ⬝ᵥ C⁻¹ *ᵥ z))) * exp (-(s ^ 2 * d) / 2)
    have hq : -((z + s • v) ⬝ᵥ C⁻¹ *ᵥ (z + s • v)) / 2 =
        -(z ⬝ᵥ C⁻¹ *ᵥ z) / 2 + s * (-(v ⬝ᵥ C⁻¹ *ᵥ z)) + -(s ^ 2 * d) / 2 := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsym, d]
      ring
    rw [hv, hq, exp_add, exp_add]
    ring
  have hse (s : ℝ) : Summable fun k => a k * exp (s * c k) := by
    refine ((summable_liftDensity μ (x + s • v) hC).div_const (e s)).congr fun k => ?_
    rw [htilt, mul_div_cancel_right₀ _ (exp_pos _).ne']
  have ha (k) : 0 ≤ a k := by
    simp only [a, MetaMathlibExt.multivariateGaussianPDFReal]
    positivity
  have he : HasDerivAt e 0 0 := by
    simpa [e] using ((((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const d).neg).div_const 2).exp)
  have hprod := (deriv_exponential_tilt ha hse).mul he
  have hfun (s : ℝ) : wrappedNormalDensity μ C (x + s • v) = (∑' k, a k * exp (s * c k)) * e s := by
    rw [wrappedNormalDensity, ← tsum_mul_right]
    exact tsum_congr (htilt s)
  have hder : HasDerivAt (fun s : ℝ => wrappedNormalDensity μ C (x + s • v))
      (∑' k, a k * c k) 0 := by
    simp only [hfun]
    simpa [e, Pi.mul_def] using hprod
  have hx := (wrappedNormalDensity_pos μ x hC).ne'
  have hlog := hder.log (by simpa using hx)
  apply hlog.congr_deriv
  simp only [zero_smul, add_zero, ← tsum_div_const]
  exact tsum_congr fun k => by dsimp [windingWeight, a, c]; ring

end ProbabilityTheory.AngularGaussian
