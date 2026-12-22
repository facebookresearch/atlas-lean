/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.PositiveKernelProducts
import MathlibExt.Analysis.SpecificLimits.RootTest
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

/-- Let the habitat be nonempty and compact, with a finite measure for which all open sets
are measurable and every nonempty open set has positive measure. Suppose the continuous kernels
lie between positive constants `k` and `Kmax` and the low-density multipliers lie between
positive constants `s` and `S`. For any environmental sequence, if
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
  have hS := hs.trans_le ((hR (e 0)).1.trans (hR (e 0)).2)
  have hB := hk.trans_le ((hK (e 0) (x, x)).1.trans (hK (e 0) (x, x)).2)
  refine tendsto_integral_forwardProduct μ hV _ (mul_pos hs hk) (mul_pos hS hB) ?_ hr hu hI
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
  by_cases hz : a = 0
  · have hne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hz, Real.zero_rpow hne, Real.log_zero, zero_div]
  · rw [Real.log_rpow (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)), div_eq_inv_mul]

/-- For two alternating dispersal steps on a compact finite-measure habitat with measurable
opens, suppose both continuous kernels are nonnegative and each row integrates to at most
one. For nonnegative annual multipliers `R₁,R₂`, if their two-stage linear product has a
nonzero eigenprofile with nonnegative eigenvalue `ρ`, then `ρ ≤ R₁R₂` and its annualized
growth `√ρ` is at most `√(R₁R₂)`. This includes a positive principal eigenprofile; it is
not an identity for products of randomly chosen kernels.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equations (9), (10), (19) and
(26)–(28), https://doi.org/10.1007/s00285-014-0774-y. The row-contraction bound is derived here:
the hypothesis bounds the integral over origins `y` at each destination `x`, whereas the paper's
argument in (19) bounds the integral over destinations `x` at each origin `y`. -/
theorem two_stage_geometric_bound (K₁ K₂ : C(X × X, ℝ)) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (hrow₁ : ∀ x, (∫ y, K₁ (x, y) ∂μ) ≤ 1) (hrow₂ : ∀ x, (∫ y, K₂ (x, y) ∂μ) ≤ 1)
    {R₁ R₂ ρ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hρ : 0 ≤ ρ) {u : C(X, ℝ)} (hu : u ≠ 0)
    (heig : R₂ • (integralOperator μ K₂ (R₁ • integralOperator μ K₁ u)) = ρ • u) :
    ρ ≤ R₁ * R₂ ∧ Real.sqrt ρ ≤ Real.sqrt (R₁ * R₂) := by
  have contract (K : C(X × X, ℝ)) (hK : 0 ≤ K) (hrow : ∀ x, (∫ y, K (x, y) ∂μ) ≤ 1)
      (v : C(X, ℝ)) : ‖integralOperator μ K v‖ ≤ ‖v‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    rw [integralOperator_apply]
    calc _ ≤ ∫ y, K (x, y) * ‖v‖ ∂μ := norm_integral_le_of_norm_le
           (((K.curry x).continuous.integrable_of_hasCompactSupport
             (HasCompactSupport.of_compactSpace _)).mul_const _) (.of_forall fun y => by
               have hk : 0 ≤ K (x, y) := hK _
               rw [norm_mul, Real.norm_eq_abs (K _), abs_of_nonneg hk]
               exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm y) (hK _))
         _ ≤ ‖v‖ := by
           rw [integral_mul_const]
           simpa using mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg v)
  have bound : ρ * ‖u‖ ≤ (R₁ * R₂) * ‖u‖ := by
    calc ρ * ‖u‖ = ‖ρ • u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
         _ = _ := congrArg norm heig.symm
         _ ≤ R₂ * ‖R₁ • integralOperator μ K₁ u‖ := by
           rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₂]
           exact mul_le_mul_of_nonneg_left (contract K₂ h₂ hrow₂ _) hR₂
         _ ≤ R₂ * (R₁ * ‖u‖) := by
           rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₁]
           exact mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left (contract K₁ h₁ hrow₁ u) hR₁) hR₂
         _ = _ := by ring
  have h : ρ ≤ R₁ * R₂ := le_of_not_gt fun hlt =>
    (not_lt_of_ge bound) (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hu))
  exact ⟨h, Real.sqrt_le_sqrt h⟩

/-- On a compact habitat with a finite measure and measurable opens, suppose the continuous
kernels and the low-density multipliers are nonnegative. In each environment continuous
growth is zero at zero, is nonnegative on positive inputs, and its per-capita value decreases
weakly to the right and tends to the multiplier at zero from above. Along any sequence of
environments whose linearized norm roots tend to `r < 1`, the nonlinear population converges
to zero in the uniform norm from every nonnegative continuous initial profile.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), Theorem 1 and Appendix A.3,
(H9) and Theorem 5.3(i), https://doi.org/10.1007/s00285-014-0774-y; pathwise form derived here. -/
theorem extinction_of_subcritical (K : A → C(X × X, ℝ)) (f : A → C(ℝ, ℝ)) (R : A → ℝ)
    (e : ℕ → A) (hK : ∀ i, 0 ≤ K i) (hR : ∀ i, 0 ≤ R i) (hzero : ∀ i, f i 0 = 0)
    (hpos : ∀ i z, 0 < z → 0 ≤ f i z)
    (hdec : ∀ i, AntitoneOn (fun z => f i z / z) (Ioi 0))
    (hslope : ∀ i, Tendsto (fun z => f i z / z) (𝓝[>] 0) (𝓝 (R i)))
    {r : ℝ} (hr : r < 1) (h : Tendsto (fun n =>
      ‖forwardProduct (fun t => R (e t) • integralOperator μ (K (e t))) n‖ ^ (n : ℝ)⁻¹)
      atTop (𝓝 r)) {u : C(X, ℝ)} (hu : 0 ≤ u) :
    Tendsto (population μ K f e u) atTop (𝓝 0) := by
  let T := fun t => R (e t) • integralOperator μ (K (e t))
  let P := forwardProduct T
  let N := population μ K f e u
  have growth (i : A) {z : ℝ} (hz : 0 ≤ z) : f i z ∈ Icc 0 (R i * z) := by
    rcases hz.eq_or_lt with he | hp
    · simp [← he, hzero]
    have hcap : f i z / z ≤ R i := by
      apply ge_of_tendsto (hslope i)
      filter_upwards [Ioo_mem_nhdsGT hp] with y hy
      exact hdec i hy.1 hp hy.2.le
    exact ⟨hpos i z hp, (div_le_iff₀ hp).mp hcap⟩
  have positive (i : A) {v : C(X, ℝ)} (hv : 0 ≤ v) : 0 ≤ integralOperator μ (K i) v := by
    intro x
    change 0 ≤ integralOperator μ (K i) v x
    rw [integralOperator_apply]
    exact integral_nonneg fun y => mul_nonneg (hK i _) (hv y)
  have monotoneK (i : A) : Monotone (integralOperator μ (K i)) := by
    intro v w hvw x
    have h' := positive i (v := w - v) (fun y => sub_nonneg.mpr (hvw y)) x
    rw [map_sub] at h'
    exact sub_nonneg.mp h'
  have bounds (n : ℕ) : 0 ≤ N n ∧ N n ≤ P n u := by
    induction n with
    | zero => exact ⟨hu, le_rfl⟩
    | succ n ih =>
      let i := e n
      have hb : (f i).comp (N n) ≤ R i • P n u := fun y =>
        (growth i (ih.1 y)).2.trans (mul_le_mul_of_nonneg_left (ih.2 y) (hR i))
      refine ⟨positive i (fun y => (growth i (ih.1 y)).1), ?_⟩
      change integralOperator μ (K i) ((f i).comp (N n)) ≤ R i • integralOperator μ (K i) (P n u)
      rw [← map_smul]
      exact monotoneK i hb
  have root : Tendsto (fun n => ‖P n‖ ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
    simpa only [one_div] using h
  have decay := (summable_norm_of_root_test_tendsto_lt_one hr root).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using decay.mul_const ‖u‖) (fun _ => norm_nonneg _) ?_
  intro n
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (P n)) (norm_nonneg u))).2
  intro x
  change ‖N n x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ N n x from (bounds n).1 x)]
  exact ((bounds n).2 x).trans (((P n u).apply_le_norm x).trans ((P n).le_opNorm u))

end Integrodifference
