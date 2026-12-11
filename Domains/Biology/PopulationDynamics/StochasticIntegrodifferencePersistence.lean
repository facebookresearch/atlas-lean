/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.PositiveKernelProducts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growth of linearized integrodifference populations -/

@[expose] public section

open ContinuousKernel MeasureTheory Filter Topology Set

namespace Integrodifference

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- For a continuous kernel `K` on the square of a compact habitat with finite measure and
measurable opens, and continuous scalar growth `f`, one step maps a continuous profile `u`
to the profile `x ↦ ∫ y, K (x,y) * f (u y) ∂μ`.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (44),
https://doi.org/10.1007/s00285-014-0774-y. -/
noncomputable def update (K : C(X × X, ℝ)) (f : C(ℝ, ℝ)) (u : C(X, ℝ)) : C(X, ℝ) :=
  integralOperator μ K (f.comp u)

/-- For a sequence `e` of environments with continuous kernels and growth functions on a
compact habitat with a finite measure and measurable opens, the nonlinear population starts
at `u` and takes the integral update in environment `e n` at transition `n`.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (44),
https://doi.org/10.1007/s00285-014-0774-y. -/
noncomputable def population (K : A → C(X × X, ℝ)) (f : A → C(ℝ, ℝ)) (e : ℕ → A)
    (u : C(X, ℝ)) : ℕ → C(X, ℝ)
  | 0 => u
  | n + 1 => update μ (K (e n)) (f (e n)) (population K f e u n)

/-- On a nonempty compact habitat with a finite measure positive on nonempty opens, suppose
the continuous kernels lie between positive constants `k` and `Kmax` and the low-density
multipliers lie between positive constants `s` and `S`. For any environmental sequence, if
the nth roots of the ordered linearized product norms tend to `r`, then for every nonzero
nonnegative continuous initial profile the nth roots of the linear population's total mass,
and of its mass divided by the initial mass, tend to `r`. The same event therefore works for
all such initial profiles. The general habitat measure replaces length measure on a river.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equations (45)–(48),
Theorem 2 and Appendix A.4, https://doi.org/10.1007/s00285-014-0774-y. -/
theorem linearized_mass_growth [Nonempty X] [μ.IsOpenPosMeasure]
    (K : A → C(X × X, ℝ)) (R : A → ℝ) (e : ℕ → A) {k Kmax s S r : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hK : ∀ i z, K i z ∈ Icc k Kmax)
    (hR : ∀ i, R i ∈ Icc s S)
    (hr : Tendsto (fun n => ‖forwardProduct (fun t => R (e t) • integralOperator μ (K (e t))) n‖ ^
      (n : ℝ)⁻¹) atTop (𝓝 r)) (u : C(X, ℝ)) (hu : 0 ≤ u) (hne : u ≠ 0) :
    let P := forwardProduct (fun t => R (e t) • integralOperator μ (K (e t)))
    let m := fun n => ∫ x, P n u x ∂μ
    Tendsto (fun n => m n ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
      Tendsto (fun n => (m n / ∫ y, u y ∂μ) ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousMap.ext h)
  have hI := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) u.continuous
    (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hu hx
  have hV : 0 < μ.real univ := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne'
    (measure_ne_top _ _)
  refine tendsto_integral_forwardProduct μ hV _ (mul_pos hs hk)
    (mul_pos (hs.trans_le ((hR (e 0)).1.trans (hR (e 0)).2)) (hk.trans_le ?_)) ?_ hr hu hI
  · exact ((hK (e 0) (x, x)).1.trans (hK (e 0) (x, x)).2)
  · intro t v hv y
    let i := e t
    have hm : 0 ≤ ∫ z, v z ∂μ := integral_nonneg fun z => hv z
    have hb := integralOperator_bounds μ (hK i) hv y
    change R i * (integralOperator μ (K i) v y) ∈ _
    constructor
    · calc (s * k) * _ = s * (k * ∫ z, v z ∂μ) := mul_assoc ..
           _ ≤ R i * _ := mul_le_mul (hR i).1 hb.1 (mul_nonneg hk.le hm) (hs.le.trans (hR i).1)
    · calc R i * _ ≤ S * (Kmax * ∫ z, v z ∂μ) :=
             mul_le_mul (hR i).2 hb.2 ((mul_nonneg hk.le hm).trans hb.1)
               (hs.le.trans ((hR i).1.trans (hR i).2))
           _ = (S * Kmax) * _ := (mul_assoc ..).symm

/-- On a compact habitat with a finite measure and measurable opens, for any sequence of
continuous kernels and real low-density multipliers, if the nth roots of the ordered product
norms tend to a positive `r`, the per-generation log norms tend to `log r`.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (45),
https://doi.org/10.1007/s00285-014-0774-y; the logarithmic form is derived here. -/
theorem log_growth (K : ℕ → C(X × X, ℝ)) (R : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => ‖forwardProduct (fun t => R t • integralOperator μ (K t)) n‖ ^
      (n : ℝ)⁻¹) atTop (𝓝 r)) :
    Tendsto (fun n => Real.log ‖forwardProduct (fun t => R t • integralOperator μ (K t)) n‖ /
      (n : ℝ)) atTop (𝓝 (Real.log r)) := by
  apply ((Real.continuousAt_log hr.ne').tendsto.comp h).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  let a := ‖forwardProduct (fun t => R t • integralOperator μ (K t)) n‖
  change Real.log (a ^ (n : ℝ)⁻¹) = Real.log a / n
  rcases (norm_nonneg _ : 0 ≤ a).eq_or_lt with hz | hp
  · have hne : (n : ℝ)⁻¹ ≠ 0 := by positivity
    simp [← hz, Real.zero_rpow hne]
  · rw [Real.log_rpow hp, div_eq_inv_mul]

/-- For two alternating dispersal steps on a compact finite-measure habitat with measurable
opens, suppose both continuous kernels are nonnegative and each row integrates to at most
one. For nonnegative annual multipliers `R₁,R₂`, if their two-stage linear product has a
nonzero eigenprofile with nonnegative eigenvalue `λ`, then `λ ≤ R₁R₂` and its annualized
growth `√λ` is at most `√(R₁R₂)`. This includes a positive principal eigenprofile; it is
not an identity for products of randomly chosen kernels.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equations (26)–(28),
https://doi.org/10.1007/s00285-014-0774-y. -/
theorem two_stage_geometric_bound (K₁ K₂ : C(X × X, ℝ)) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (hrow₁ : ∀ x, (∫ y, K₁ (x, y) ∂μ) ≤ 1) (hrow₂ : ∀ x, (∫ y, K₂ (x, y) ∂μ) ≤ 1)
    {R₁ R₂ λ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hλ : 0 ≤ λ) {u : C(X, ℝ)} (hu : u ≠ 0)
    (heig : R₂ • (integralOperator μ K₂ (R₁ • integralOperator μ K₁ u)) = λ • u) :
    λ ≤ R₁ * R₂ ∧ Real.sqrt λ ≤ Real.sqrt (R₁ * R₂) := by
  have contract (K : C(X × X, ℝ)) (hK : 0 ≤ K) (hrow : ∀ x, (∫ y, K (x, y) ∂μ) ≤ 1)
      (v : C(X, ℝ)) : ‖integralOperator μ K v‖ ≤ ‖v‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    rw [integralOperator_apply]
    calc _ ≤ ∫ y, K (x, y) * ‖v‖ ∂μ := norm_integral_le_of_norm_le
           (((K.curry x).continuous.integrable_of_hasCompactSupport
             (HasCompactSupport.of_compactSpace _)).mul_const _) (.of_forall fun y => by
               rw [norm_mul, Real.norm_eq_abs (K _), abs_of_nonneg (hK _)]
               exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm y) (hK _))
         _ ≤ ‖v‖ := by
           rw [integral_mul_const]
           simpa using mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg v)
  have bound : λ * ‖u‖ ≤ (R₁ * R₂) * ‖u‖ := by
    calc λ * ‖u‖ = ‖λ • u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hλ]
         _ = _ := congrArg norm heig.symm
         _ ≤ R₂ * ‖R₁ • integralOperator μ K₁ u‖ := by
           rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₂]
           exact mul_le_mul_of_nonneg_left (contract K₂ h₂ hrow₂ _) hR₂
         _ ≤ R₂ * (R₁ * ‖u‖) := by
           rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₁]
           exact mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left (contract K₁ h₁ hrow₁ u) hR₁) hR₂
         _ = _ := by ring
  have h := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp bound
  exact ⟨h, Real.sqrt_le_sqrt h⟩

end Integrodifference
