/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.GreensOperator
public import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.OperatorTheory.LpKernelIntegralOperatorBounded

/-!
# Spatial balance in a two-population rate model

The excitatory and inhibitory profiles are real `L²` classes on `[0,1]`. The mean-field
current is a model input-output relation, not a limit theorem for a spiking process.
A signed solution of its balance equation need not represent nonnegative firing rates.

Source: C. Ebsch and R. Rosenbaum, *Spatially extended balanced networks without
translationally invariant connectivity* (2020), equations (2)–(10), (14)–(15),
<https://doi.org/10.1186/s13408-020-00085-w>.
-/

namespace Domains.Biology.Neuroscience.SpatialBalanceFredholm

open MeasureTheory Set Filter Matrix
open MathlibExt.Analysis.ODE.GreensOperator
open scoped Topology BigOperators Matrix

noncomputable section

private abbrev μ := volume.restrict (Icc (0 : ℝ) 1)

/-- Two signed spatial profiles, on the unit interval with Lebesgue measure. The finite
product norm is the maximum of the two component `L²` norms. -/
public abbrev Profiles := Fin 2 → L2UnitInterval

/-- For all real `x` and `y`, `greensKernel x y = min x y - x * y`. On `[0,1]` this
identifies the Dirichlet Green kernel with the spatial factor in the connection probability.

Source: Ebsch and Rosenbaum (2020), Eq. (3), <https://doi.org/10.1186/s13408-020-00085-w>. -/
private theorem greensKernel_eq_min_sub (x y : ℝ) : greensKernel x y = min x y - x * y := by
  rcases le_total x y with h | h
  · rw [greensKernel, min_eq_left h, max_eq_right h]
    ring
  · rw [greensKernel, min_eq_right h, max_eq_left h]
    ring

/-- The effective weight from presynaptic population `b` to postsynaptic population `a` is
`weights p j q a b = 12 * p a b * j a b * q b`. The formula accepts arbitrary real inputs.
In the model, `p a b` is the spatial mean connection probability; the connection probability
at `(x,y)` is `12 * p a b * (min x y - x*y)` and must lie in `[0,1]` on the unit square.
The synaptic strength `j a b` is positive in the excitatory column and negative in the
inhibitory column, and the two positive population fractions `q b` sum to one.

Source: Ebsch and Rosenbaum (2020), Eqs. (2), (3), (7),
<https://doi.org/10.1186/s13408-020-00085-w>. -/
@[expose] public def weights (p j : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b => 12 * p a b * j a b * q b

private theorem existsGreen : ∃ A : L2UnitInterval →L[ℝ] L2UnitInterval,
    ∀ f : L2UnitInterval, ⇑(A f) =ᵐ[μ] fun x => ∫ y, greensKernel x y * f y ∂μ := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have he : ν = μ := Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hk : MemLp (fun z : ℝ × ℝ => greensKernel z.1 z.2) 2 (ν.prod ν) := by
    have hc : Continuous (fun z : ℝ × ℝ => greensKernel z.1 z.2) :=
      (continuous_fst.min continuous_snd).mul
        (continuous_const.sub (continuous_fst.max continuous_snd))
    apply MemLp.of_bound hc.aestronglyMeasurable 1
    dsimp [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    obtain ⟨hx, hy⟩ := hz
    change z.1 ∈ Ioo 0 1 at hx
    change z.2 ∈ Ioo 0 1 at hy
    have h₁ : min z.1 z.2 ∈ Icc 0 1 := ⟨le_min hx.1.le hy.1.le, (min_le_left ..).trans hx.2.le⟩
    have h₂ : 1 - max z.1 z.2 ∈ Icc 0 1 := ⟨sub_nonneg.mpr (max_le hx.2.le hy.2.le),
      sub_le_self _ (hx.1.le.trans (le_max_left ..))⟩
    rw [greensKernel, abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
    exact (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2
  open MathlibExt.Analysis.OperatorTheory.LpKernelIntegralOperatorBoundedWanted in
  have h := (integrable_kernel_mul_and_exists_clm_integral_operator
    2 2 (by norm_num) (by norm_num) (by
      simpa only [one_div] using (ENNReal.holderConjugate_iff.mp (inferInstance :
        ENNReal.HolderConjugate 2 2))) _ hk).2
  change ∃ A : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ∀ f : Lp ℝ 2 ν,
    ⇑(A f) =ᵐ[ν] fun x => ∫ y, greensKernel x y * f y ∂ν at h
  change ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
    ⇑(A f) =ᵐ[μ] fun x => ∫ y, greensKernel x y * f y ∂μ
  rw [← he]
  exact h

private def green : L2UnitInterval →L[ℝ] L2UnitInterval := existsGreen.choose

/-- Recurrent mean-field operator for a real matrix of effective population weights, acting
on a pair of profiles on the unit interval. Each connection integrates the Dirichlet Green
kernel against the presynaptic profile. -/
public def recurrent (A : Matrix (Fin 2) (Fin 2) ℝ) : Profiles →L[ℝ] Profiles :=
  ContinuousLinearMap.pi fun a => ∑ b, A a b • green.comp (ContinuousLinearMap.proj b)

private theorem recurrent_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Profiles) (a : Fin 2) :
    recurrent A r a = ∑ b, A a b • green (r b) := by
  simp [recurrent, Fin.sum_univ_two]

/-- For each postsynaptic population and almost every location, recurrence is the sum of
its two weighted spatial integrals against `min x y - x*y`, with Lebesgue measure on `[0,1]`. -/
public theorem recurrent_ae (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Profiles) (a : Fin 2) :
    ⇑(recurrent A r a) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x =>
      ∑ b, A a b * ∫ y in Icc (0 : ℝ) 1, (min x y - x * y) * r b y := by
  rw [recurrent_apply, Fin.sum_univ_two]
  have h (b : Fin 2) := existsGreen.choose_spec (r b)
  filter_upwards [Lp.coeFn_add (A a 0 • green (r 0)) (A a 1 • green (r 1)),
    Lp.coeFn_smul (A a 0) (green (r 0)), Lp.coeFn_smul (A a 1) (green (r 1)),
    h 0, h 1] with x hx h₀ h₁ e₀ e₁
  change green (r 0) x = _ at e₀
  change green (r 1) x = _ at e₁
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₀, h₁, e₀, e₁,
    Fin.sum_univ_two, greensKernel_eq_min_sub] using hx

/-- For natural size `N`, external drive `F` and rate profile `r`, the two-population
mean-field current is `meanCurrent N A F r = √N • (recurrent A r + F)`. Here `recurrent A`
is the Green integral with population weights `A` on `[0,1]`; equality is in the pair of
real `L²` spaces. This defines a mean-field quantity, not a limit of spike trains.

Source: Ebsch and Rosenbaum (2020), Eq. (5), <https://doi.org/10.1186/s13408-020-00085-w>. -/
@[expose] public def meanCurrent (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) (F r : Profiles) :
    Profiles := Real.sqrt N • (recurrent A r + F)

private theorem inv_root_tendsto : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- In the two-population Green mean-field model with fixed weights and drive, a strong `L²`
limit of the rates solves the first-kind balance equation if the `L²` norms of the mean
currents are eventually bounded. Boundedness does not assert existence of a rate limit. -/
public theorem balance_of_bounded_current (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Profiles)
    {r : ℕ → Profiles} {rLim : Profiles} (hr : Tendsto r atTop (𝓝 rLim))
    (hb : ∃ C : ℝ, ∀ᶠ N in atTop, ‖meanCurrent N A F (r N)‖ ≤ C) :
    recurrent A rLim + F = 0 := by
  obtain ⟨C, hC⟩ := hb
  apply tendsto_nhds_unique (((recurrent A).continuous.continuousAt.tendsto.comp hr).add_const F)
  apply squeeze_zero_norm' (a := fun N : ℕ => (Real.sqrt N)⁻¹ * C)
  · filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with N hN hpos
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hpos)
    change ‖recurrent A (r N) + F‖ ≤ (Real.sqrt N)⁻¹ * C
    rw [← inv_mul_cancel_left₀ hs.ne' ‖recurrent A (r N) + F‖]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
    simpa only [meanCurrent, norm_smul, Real.norm_eq_abs, abs_of_pos hs] using hN
  · simpa using inv_root_tendsto.mul_const C

/-- The first sine mode with population amplitudes `R`: its representative is
`R a * sin (π*x)` rather than the normalized basis function. -/
@[expose] public def sineProfile (R : Fin 2 → ℝ) : Profiles :=
  fun a => (R a / Real.sqrt 2) • sineHilbertBasis 1

/-- For any real amplitudes `R` and either population `a`, the `L²` component satisfies
`sineProfile R a x = R a * sin (π*x)` for Lebesgue-almost every `x ∈ [0,1]`. The amplitude
multiplies the unnormalized sine, not the unit-norm function `√2 * sin (π*x)`.

Source: Ebsch and Rosenbaum (2020), Eqs. (14)–(15), <https://doi.org/10.1186/s13408-020-00085-w>.
-/
public theorem sineProfile_ae (R : Fin 2 → ℝ) (a : Fin 2) :
    ⇑(sineProfile R a) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x => R a * Real.sin (Real.pi * x) := by
  filter_upwards [Lp.coeFn_smul (R a / Real.sqrt 2) (sineHilbertBasis 1),
    sineHilbertBasis_coe 1] with x hs he
  change sineProfile R a x = _ at hs
  rw [hs, Pi.smul_apply, smul_eq_mul, he]
  simp only [sineBasisFun, PNat.one_coe, Nat.cast_one, one_mul]
  field_simp

private theorem green_first : green (sineHilbertBasis 1) =
    (Real.pi ^ 2)⁻¹ • sineHilbertBasis 1 := by
  let b := sineHilbertBasis 1
  apply Lp.ext
  filter_upwards [existsGreen.choose_spec b, ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_smul (Real.pi ^ 2)⁻¹ b, sineHilbertBasis_coe 1] with x hx hxI hs hb
  calc
    green b x = ∫ y, greensKernel x y * b y ∂μ := hx
    _ = ∫ y, greensKernel x y * sineBasisFun 1 y ∂μ := integral_congr_ae
      ((sineHilbertBasis_coe 1).mono fun y hy => congrArg (greensKernel x y * ·) hy)
    _ = ∫ y in (0 : ℝ)..1, greensKernel x y * sineBasisFun 1 y := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm
    _ = greensEigenvalue 1 * sineBasisFun 1 x := greens_kernel_integral_sine_eq 1 x hxI.1 hxI.2
    _ = ((Real.pi ^ 2)⁻¹ • b) x := by
      rw [hs, Pi.smul_apply, smul_eq_mul, hb]
      simp [greensEigenvalue]

/-- In the first sine mode the actual two-population Green integral acts by `A/π²`
on the amplitudes. -/
public theorem recurrent_sineProfile (A : Matrix (Fin 2) (Fin 2) ℝ) (R : Fin 2 → ℝ) :
    recurrent A (sineProfile R) = sineProfile ((Real.pi ^ 2)⁻¹ • (A *ᵥ R)) := by
  funext a
  rw [recurrent_apply, Fin.sum_univ_two]
  simp only [sineProfile, map_smul, green_first, smul_smul, ← add_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  congr 1
  ring

private theorem sineProfile_injective : Function.Injective sineProfile := by
  intro R S h
  have hb := sineHilbertBasis.orthonormal.ne_zero (1 : ℕ+)
  funext a
  have he := smul_left_injective ℝ hb (congrFun h a)
  exact (div_left_inj₀ (by positivity : Real.sqrt 2 ≠ 0)).mp he

/-- For a real two-population weight matrix `A`, gains `g` and scale `ε`, the first-mode
matrix is `modeMatrix A g ε = (ε * π²) • D - A`, where `D` is diagonal with entries
`(g a)⁻¹`. This formula accepts all real gains, with `0⁻¹ = 0`. In the firing-rate model
both gains are strictly positive and `ε = 1/√N` for `N > 0`; `ε = 0` gives `-A`.

Source: Ebsch and Rosenbaum (2020), Eq. (15), <https://doi.org/10.1186/s13408-020-00085-w>. -/
@[expose] public def modeMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (ε * Real.pi ^ 2) • diagonal (fun a => (g a)⁻¹) - A

/-- Let `r(x) = R sin(πx)` and `F(x) = f sin(πx)` on `[0,1]`, with real two-population
amplitudes `R` and `f`. Write `W` for the Green integral with weight matrix `A` and `D` for
the diagonal matrix with entries `(g a)⁻¹`. Then `W r + F = ε D r` in `L²` if and only if
`(ε π² D - A) R = π² f`. The equivalence needs no invertibility or positivity: division
by zero is zero. In the active firing-rate closure both gains must be strictly positive;
the algebraic equivalence alone does not make a signed solution a firing rate.

Source: Ebsch and Rosenbaum (2020), Eqs. (10), (15),
<https://doi.org/10.1186/s13408-020-00085-w>. -/
public theorem sine_closure_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (g R f : Fin 2 → ℝ) (ε : ℝ) :
    recurrent A (sineProfile R) + sineProfile f = (fun a => (ε / g a) • sineProfile R a) ↔
      modeMatrix A g ε *ᵥ R = Real.pi ^ 2 • f := by
  rw [recurrent_sineProfile]
  have hAdd (u v : Fin 2 → ℝ) : sineProfile u + sineProfile v = sineProfile (u + v) := by
    funext a
    simp [sineProfile, add_div, add_smul]
  have hScale : (fun a => (ε / g a) • sineProfile R a) =
      sineProfile (fun a => ε / g a * R a) := by
    funext a
    simp only [sineProfile, smul_smul]
    congr 1
    ring
  rw [hAdd, hScale, sineProfile_injective.eq_iff, funext_iff, funext_iff]
  apply forall_congr'
  intro a
  simp only [modeMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
  rw [inv_mul_eq_div, ← eq_sub_iff_add_eq, div_eq_iff (by positivity : Real.pi ^ 2 ≠ 0)]
  constructor <;> intro h <;> linear_combination -h

/-- `Rectified N A F r g` means that for each of the two populations `a` and Lebesgue-almost
every `x ∈ [0,1]`, `r a x = g a * max (I a x) 0`, where `I = √N • (recurrent A r + F)`
is the mean-field current for weights `A`, external drive `F` and profiles `r`. The raw
predicate permits any real gains; its firing-rate interpretation requires `g a > 0` for
both populations. Strictly positive rates are not required for rectification.

Source: Ebsch and Rosenbaum (2020), rectified gain law preceding Eq. (10),
<https://doi.org/10.1186/s13408-020-00085-w>. -/
@[expose] public def Rectified (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) (F r : Profiles)
    (g : Fin 2 → ℝ) : Prop := ∀ a, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      r a x = g a * max (meanCurrent N A F r a x) 0

/-- At positive network size, with positive gains and almost-everywhere strictly positive
rates in each population, rectification is equivalent to the linear gain closure. Inactive
regions of positive measure do not satisfy this argument. -/
public theorem rectified_iff_of_active {N : ℕ} (hN : 0 < N) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (F r : Profiles) (g : Fin 2 → ℝ) (hg : ∀ a, 0 < g a)
    (hr : ∀ a, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 < r a x) :
    Rectified N A F r g ↔ recurrent A r + F = (fun a => ((Real.sqrt N)⁻¹ / g a) • r a) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  let u := recurrent A r + F
  have he (a : Fin 2) : ⇑(meanCurrent N A F r a) =ᵐ[μ] fun x => Real.sqrt N * u a x :=
    Lp.coeFn_smul _ _
  have hd (a : Fin 2) := Lp.coeFn_smul ((Real.sqrt N)⁻¹ / g a) (r a)
  constructor
  · intro h
    funext a
    apply Lp.ext
    filter_upwards [h a, hr a, he a, hd a] with x hx hp hc hv
    rw [hc] at hx
    have hpos : 0 < max (Real.sqrt N * u a x) 0 := by
      by_contra! hn
      exact hp.not_ge (hx.trans_le (mul_nonpos_of_nonneg_of_nonpos (hg a).le hn))
    have hcur : 0 < Real.sqrt N * u a x := lt_of_not_ge fun hn => by
      simp [max_eq_right hn] at hpos
    rw [max_eq_left hcur.le] at hx
    change u a x = _
    rw [hv, Pi.smul_apply, smul_eq_mul, hx]
    field_simp [(hg a).ne']
  · intro h a
    have eqv := congrFun h a
    change u a = _ at eqv
    filter_upwards [hr a, he a, hd a] with x hp hc hv
    have hu : u a x = ((Real.sqrt N)⁻¹ / g a) * r a x := by
      rw [eqv]; exact hv
    have hga := hg a
    rw [hc, hu, max_eq_left (by positivity)]
    field_simp [hga.ne']

/-- A first sine mode with positive amplitudes is positive in both populations almost
everywhere on the unit interval. Its continuous representative vanishes at the endpoints. -/
public theorem sineProfile_active {R : Fin 2 → ℝ} (hR : ∀ a, 0 < R a) (a : Fin 2) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 < sineProfile R a x := by
  have hi : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
    rw [show μ = volume.restrict (Ioo (0 : ℝ) 1) from Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [sineProfile_ae R a, hi] with x hx hI
  rw [hx]
  exact mul_pos (hR a) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hI.1)
    (mul_lt_of_lt_one_right Real.pi_pos hI.2))

/-- For positive size, gains and first-mode amplitudes, the rectified gain law holds
exactly when the amplitudes solve the finite-size matrix equation at `ε = 1/√N`. -/
public theorem rectified_sine_iff {N : ℕ} (hN : 0 < N) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g R f : Fin 2 → ℝ) (hg : ∀ a, 0 < g a) (hR : ∀ a, 0 < R a) :
    Rectified N A (sineProfile f) (sineProfile R) g ↔
      modeMatrix A g (Real.sqrt N)⁻¹ *ᵥ R = Real.pi ^ 2 • f :=
  (rectified_iff_of_active hN A _ _ g hg (sineProfile_active hR)).trans (sine_closure_iff ..)

/-- In the first sine mode, the first-kind balance equation is `A R = -π² f`. This is an
equation for signed profiles, not an assertion of positivity or stability. -/
public theorem sine_balance_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (R f : Fin 2 → ℝ) :
    recurrent A (sineProfile R) + sineProfile f = 0 ↔ A *ᵥ R = -(Real.pi ^ 2 • f) := by
  have hz : (fun _ : Fin 2 => (0 : L2UnitInterval)) = (0 : Profiles) := rfl
  simpa [modeMatrix, neg_mulVec, neg_eq_iff_eq_neg, hz] using
    sine_closure_iff A (fun _ => 1) R f 0

private lemma solve_iff (B : Matrix (Fin 2) (Fin 2) ℝ) (R b : Fin 2 → ℝ) (h : B.det ≠ 0) :
    B *ᵥ R = b ↔ R = B⁻¹ *ᵥ b := by
  constructor
  · rintro rfl
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

/-- On `[0,1]` take signed profiles `r(x) = R sin(πx)` and drive `F(x) = f sin(πx)`.
Let `W` be the Green integral with population weights `A`, let `D` be diagonal with
entries `(g a)⁻¹`, and put `M = ε π² D - A`. If `det M ≠ 0`, then `W r + F = ε D r`
in `L²` if and only if `R = M⁻¹ (π² f)`. This first-mode statement allows arbitrary real
gains with `0⁻¹ = 0`. The finite-size firing-rate interpretation uses strictly positive
gains and `ε = 1/√N` for `N > 0`; the formula alone does not imply nonnegative rates.

Source: Ebsch and Rosenbaum (2020), Eq. (15), <https://doi.org/10.1186/s13408-020-00085-w>. -/
public theorem nonresonant_sine_closure (A : Matrix (Fin 2) (Fin 2) ℝ) (g R f : Fin 2 → ℝ)
    (ε : ℝ) (h : (modeMatrix A g ε).det ≠ 0) :
    recurrent A (sineProfile R) + sineProfile f = (fun a => (ε / g a) • sineProfile R a) ↔
      R = (modeMatrix A g ε)⁻¹ *ᵥ (Real.pi ^ 2 • f) :=
  (sine_closure_iff ..).trans (solve_iff _ _ _ h)

/-- For nonsingular population weights, sufficiently large sizes are nonresonant in the
first mode. The finite-size signed first-mode profiles converge in `L²` to the balanced
profile with amplitudes `-A⁻¹ (π² f)`. These linear solutions need not be firing rates. -/
public theorem nonresonant_sine_limit (A : Matrix (Fin 2) (Fin 2) ℝ) (g f : Fin 2 → ℝ)
    (hA : A.det ≠ 0) :
    (∀ᶠ N : ℕ in atTop, (modeMatrix A g (Real.sqrt N)⁻¹).det ≠ 0) ∧
    Tendsto (fun N : ℕ => sineProfile ((modeMatrix A g (Real.sqrt N)⁻¹)⁻¹ *ᵥ (Real.pi ^ 2 • f)))
      atTop (𝓝 (sineProfile (-(A⁻¹ *ᵥ (Real.pi ^ 2 • f))))) := by
  have hc : Continuous (modeMatrix A g) := by unfold modeMatrix; fun_prop
  have hm : Tendsto (fun N : ℕ => modeMatrix A g (Real.sqrt N)⁻¹) atTop (𝓝 (-A)) := by
    rw [← show modeMatrix A g 0 = -A by simp [modeMatrix]]
    exact hc.continuousAt.tendsto.comp inv_root_tendsto
  have hd : (-A).det ≠ 0 := by simp [Matrix.det_neg, hA]
  refine ⟨(continuous_id.matrix_det.continuousAt.tendsto.comp hm).eventually_ne hd, ?_⟩
  have hi := (continuousAt_matrix_inv (-A) (by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd)).tendsto.comp hm
  let b := Real.pi ^ 2 • f
  have hv : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M *ᵥ b) :=
    continuous_id.matrix_mulVec continuous_const
  have hp : Continuous sineProfile := continuous_pi fun a =>
    ((continuous_apply a).div_const _).smul continuous_const
  have he : (-A)⁻¹ *ᵥ b = -(A⁻¹ *ᵥ b) := by
    symm
    apply (solve_iff (-A) _ _ hd).mp
    rw [neg_mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  change Tendsto _ atTop (𝓝 (sineProfile (-(A⁻¹ *ᵥ b))))
  rw [← he]
  exact hp.continuousAt.tendsto.comp (hv.continuousAt.tendsto.comp hi)

/-- On the unit square the connection rule `12 p (min x y - x*y)` is a valid probability
at every pair of locations exactly when its scalar parameter belongs to `[0,1/3]`. -/
public theorem connection_probability_iff (p : ℝ) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 12 * p * greensKernel x y ∈ Icc 0 1) ↔
      p ∈ Icc 0 (1 / 3) := by
  constructor
  · intro h
    have hv := h (1 / 2) (by constructor <;> norm_num) (1 / 2) (by constructor <;> norm_num)
    norm_num [greensKernel, mem_Icc] at hv
    constructor <;> linarith [hv.1, hv.2]
  · rintro ⟨hp, hq⟩ x hx y hy
    have hm : 0 ≤ min x y := le_min hx.1 hy.1
    have hM : max x y ≤ 1 := max_le hx.2 hy.2
    have hab : min x y ≤ max x y := (min_le_left ..).trans (le_max_left ..)
    have hk : 0 ≤ greensKernel x y := mul_nonneg hm (sub_nonneg.mpr hM)
    have hb : greensKernel x y ≤ 1 / 4 := by
      calc
        greensKernel x y ≤ min x y * (1 - min x y) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) hm
        _ ≤ 1 / 4 := by nlinarith [sq_nonneg (min x y - 1 / 2)]
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hb hp]⟩

/-- With nonsingular population weights and first-mode drive, the signed balanced
amplitudes are `-A⁻¹ (π² f)` within the sine ansatz. -/
public theorem nonsingular_sine_balance (A : Matrix (Fin 2) (Fin 2) ℝ) (R f : Fin 2 → ℝ)
    (h : A.det ≠ 0) : recurrent A (sineProfile R) + sineProfile f = 0 ↔
      R = -(A⁻¹ *ᵥ (Real.pi ^ 2 • f)) := by
  rw [sine_balance_iff, solve_iff _ _ _ h, mulVec_neg]

end

end Domains.Biology.Neuroscience.SpatialBalanceFredholm
