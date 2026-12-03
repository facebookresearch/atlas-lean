/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local algebraic cusp parametrization for a Russell-type curve (generic part)

Consider a splitting
`P u v = (v - 1) ^ 15 + u * R u v` with `R` real analytic and `R 0 1 = K > 0`.

* `exists_analytic_implicit`: real-analytic implicit function theorem for `F : ℝ × ℝ → ℝ`
  (from Mathlib's `C^ω` implicit function theorem and `ContDiffAt.analyticAt`).
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Guillera1103.RussellCusp

/-! ### Real-analytic implicit function theorem in two real variables -/

private theorem exists_analytic_implicit (F : ℝ × ℝ → ℝ) {t₀ y₀ c : ℝ}
    (hF : AnalyticAt ℝ F (t₀, y₀)) (h0 : F (t₀, y₀) = 0)
    (hd : HasDerivAt (fun y => F (t₀, y)) c y₀) (hc : c ≠ 0) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ t₀ ∧ φ t₀ = y₀ ∧ ∀ᶠ t in 𝓝 t₀, F (t, φ t) = 0 := by
  have cdf : ContDiffAt ℝ ω F (t₀, y₀) := hF.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hfd : HasFDerivAt F (fderiv ℝ F (t₀, y₀)) (t₀, y₀) := hF.differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun y : ℝ => ((t₀, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y₀ :=
    (hasDerivAt_const y₀ t₀).prodMk (hasDerivAt_id y₀)
  have hcomp := hfd.comp_hasDerivAt y₀ hpath
  have hval : fderiv ℝ F (t₀, y₀) ((0 : ℝ), (1 : ℝ)) = c := hcomp.unique hd
  have if₂ : (fderiv ℝ F (t₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), ?_⟩
    ext
    simp [hval]
  refine ⟨cdf.implicitFunction pn if₂, (cdf.contDiffAt_implicitFunction pn if₂).analyticAt,
    cdf.implicitFunction_apply_self pn if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with t ht
  rw [ht, h0]

/-! ### The cusp germ from a splitting `P = (v - 1)¹⁵ + u R` -/

section Germ

variable (P R : ℝ → ℝ → ℝ)

/- The divided equation `P(t¹⁵ h, 1 - t) / t¹⁵`. -/
def Qdiv (p : ℝ × ℝ) : ℝ := -1 + p.2 * R (p.1 ^ 15 * p.2) (1 - p.1)

private theorem P_param (hsplit : ∀ u v, P u v = (v - 1) ^ 15 + u * R u v) (t h : ℝ) :
    P (t ^ 15 * h) (1 - t) = t ^ 15 * Qdiv R (t, h) := by
  rw [hsplit]; simp only [Qdiv]; ring

/- Data of the analytic cusp germ in the regular parameter `t = 1 - v`. -/
structure CuspData (K : ℝ) where
  /- `u = t¹⁵ h(t)`. -/
  h : ℝ → ℝ
  /- `β = t b(t)`. -/
  b : ℝ → ℝ
  h_an : AnalyticAt ℝ h 0
  b_an : AnalyticAt ℝ b 0
  h_zero : h 0 = K⁻¹
  b_zero : b 0 = 2
  eq_h : ∀ᶠ t in 𝓝 0, Qdiv R (t, h t) = 0
  eq_b : ∀ᶠ t in 𝓝 0,
    b t ^ 2 - (2 - t + t ^ 29 * h t ^ 2) * b t + t ^ 28 * h t ^ 2 = 0

theorem exists_cuspData (hR : ∀ q : ℝ × ℝ, AnalyticAt ℝ (fun p : ℝ × ℝ => R p.1 p.2) q)
    {K : ℝ} (hK : R 0 1 = K) (hK0 : K ≠ 0) : Nonempty (CuspData R K) := by
  -- the equation for `h`
  have hQ : AnalyticAt ℝ (Qdiv R) (0, K⁻¹) := by
    have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) ((0 : ℝ), K⁻¹) := analyticAt_fst
    have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) ((0 : ℝ), K⁻¹) := analyticAt_snd
    have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1 ^ 15 * p.2, 1 - p.1) : ℝ × ℝ)) (0, K⁻¹) :=
      ((hf.pow 15).mul hs).prod (analyticAt_const.sub hf)
    have h1 := (hR _).comp hg
    unfold Qdiv
    exact analyticAt_const.add (analyticAt_snd.mul h1)
  have hQfun : (fun y => Qdiv R (0, y)) = fun y => -1 + y * K := by
    funext y; simp [Qdiv, hK]
  have hQd : HasDerivAt (fun y => Qdiv R (0, y)) K K⁻¹ := by
    rw [hQfun]
    simpa using ((hasDerivAt_id K⁻¹).mul_const K).const_add (-1)
  have hQ0 : Qdiv R (0, K⁻¹) = 0 := by simp [Qdiv, hK, hK0]
  obtain ⟨h, h_an, h_zero, eq_h⟩ := exists_analytic_implicit (Qdiv R) hQ hQ0 hQd hK0
  -- the equation for `b`
  set Fb : ℝ × ℝ → ℝ := fun p =>
    p.2 ^ 2 - (2 - p.1 + p.1 ^ 29 * h p.1 ^ 2) * p.2 + p.1 ^ 28 * h p.1 ^ 2 with hFb
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) ((0 : ℝ), (2 : ℝ)) := analyticAt_fst
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) ((0 : ℝ), (2 : ℝ)) := analyticAt_snd
  have hh1 : AnalyticAt ℝ (fun p : ℝ × ℝ => h p.1) ((0 : ℝ), (2 : ℝ)) :=
    AnalyticAt.comp (g := h) (f := fun p : ℝ × ℝ => p.1) (x := ((0 : ℝ), (2 : ℝ))) h_an hf
  have hFban : AnalyticAt ℝ Fb (0, 2) := by
    simp only [hFb]
    exact ((hs.pow 2).sub ((analyticAt_const.sub hf |>.add ((hf.pow 29).mul (hh1.pow 2))).mul
      hs)).add ((hf.pow 28).mul (hh1.pow 2))
  have hFbfun : (fun y => Fb (0, y)) = fun y => y ^ 2 - 2 * y := by
    funext y; simp [hFb]
  have hFbd : HasDerivAt (fun y => Fb (0, y)) 2 2 := by
    rw [hFbfun]
    have := ((hasDerivAt_pow 2 (2 : ℝ)).fun_sub ((hasDerivAt_id' (2 : ℝ)).const_mul 2))
    convert this using 1; norm_num
  have hFb0 : Fb (0, 2) = 0 := by simp [hFb]; norm_num
  obtain ⟨b, b_an, b_zero, eq_b⟩ := exists_analytic_implicit Fb hFban hFb0 hFbd two_ne_zero
  exact ⟨⟨h, b, h_an, b_an, h_zero, b_zero, eq_h, eq_b⟩⟩

/- The germ in the regular parameter `t`: the curve point, the Russell-form identities and the
closed form `b = (s + √(s² - 4 t²⁸ h²)) / 2`. -/
theorem CuspData.eventually_param (hsplit : ∀ u v, P u v = (v - 1) ^ 15 + u * R u v) {K : ℝ}
    (D : CuspData R K) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      P (t ^ 15 * D.h t) (1 - t) = 0 ∧
      (t ^ 29 * D.h t ^ 2 / D.b t) * (t * D.b t) = (t ^ 15 * D.h t) ^ 2 ∧
      (1 - t ^ 29 * D.h t ^ 2 / D.b t) * (1 - t * D.b t) = (1 - t) ^ 2 ∧
      D.b t = ((2 - t + t ^ 29 * D.h t ^ 2) +
        √((2 - t + t ^ 29 * D.h t ^ 2) ^ 2 - 4 * t ^ 28 * D.h t ^ 2)) / 2 := by
  have hcont : ContinuousAt (fun t => 2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2)) 0 :=
    (((analyticAt_const.mul D.b_an).sub ((analyticAt_const.sub analyticAt_id).add
      ((analyticAt_id.pow 29).mul (D.h_an.pow 2)))).continuousAt)
  have hpos2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2) :=
    hcont.eventually (lt_mem_nhds (by simp [D.b_zero]))
  have bpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D.b t :=
    D.b_an.continuousAt.eventually (lt_mem_nhds (by rw [D.b_zero]; norm_num))
  filter_upwards [D.eq_h, D.eq_b, hpos2, bpos] with t hQ hB h2 hb
  have hbne : D.b t ≠ 0 := hb.ne'
  refine ⟨by rw [P_param P R hsplit, hQ, mul_zero], by field_simp, ?_, ?_⟩
  · field_simp
    linear_combination (-t) * hB
  · have hsq : (2 - t + t ^ 29 * D.h t ^ 2) ^ 2 - 4 * t ^ 28 * D.h t ^ 2 =
        (2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2)) ^ 2 := by linear_combination (-4) * hB
    rw [hsq, Real.sqrt_sq h2.le]
    ring

end Germ

end Guillera1103.RussellCusp

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
