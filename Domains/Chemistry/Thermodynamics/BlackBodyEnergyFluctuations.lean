/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy fluctuations of black-body radiation

At positive frequency `ν` and absolute temperature `T`, with `h, c, k > 0`, Einstein's
fluctuation formula splits the scaled thermal derivative of Planck's spectral energy density
into a particle term linear in the density and a wave term quadratic in it. The Wien law
retains only the particle term; the Rayleigh–Jeans law retains only the wave term. Their
relative size for the Planck law changes at `hν/(kT) = log 2`.

The densities are total real-valued functions; values at a zero denominator use Lean's real
division and are not physical laws. Finite bands below use the continuum model of independent
thermal photon modes in positive volume, not the discrete spectrum of a finite cavity. The
mode density counts both polarizations. A left-endpoint value describes the limit of shrinking
bandwidth, not an exact replacement for a finite-band integral.

References: A. Einstein, *Zum gegenwärtigen Stande des Strahlungsproblems* (1909),
[English translation](https://doi.org/10.1515/9780691272184-010); S. Varró,
[Einstein's fluctuation formula: a historical overview](https://arxiv.org/abs/quant-ph/0611023v1),
Eqs. (3), (5), (10)–(14) and §3.3.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.BlackBodyEnergyFluctuations

noncomputable section

/-- Planck spectral energy per unit volume per unit frequency for positive `h, c, k, ν, T`.
The formula is defined on all reals by total division; only positive inputs are physical. -/
def planckDensity (h c k ν T : ℝ) : ℝ :=
  (8 * Real.pi * h * ν ^ 3 / c ^ 3) / (Real.exp (h * ν / (k * T)) - 1)

/-- Wien spectral energy density for positive `h, c, k, ν, T`. It approximates the Planck
density when `x = hν/(kT)` is large (`x ≫ 1`). Only the formula extends to all real inputs. -/
def wienDensity (h c k ν T : ℝ) : ℝ :=
  (8 * Real.pi * h * ν ^ 3 / c ^ 3) * Real.exp (-(h * ν / (k * T)))

/-- Rayleigh–Jeans spectral energy density for positive `c, k, ν, T`. For `h > 0` it
approximates the Planck density when `x = hν/(kT)` is small (`x ≪ 1`). The formula itself
is independent of `h` and is defined for all real inputs. -/
def rayleighJeansDensity (c k ν T : ℝ) : ℝ :=
  8 * Real.pi * ν ^ 2 * k * T / c ^ 3

private theorem denom_pos {h k ν T : ℝ} (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    0 < Real.exp (h * ν / (k * T)) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

private theorem hasDerivAt_exponent {h k ν T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun t => h * ν / (k * t)) (-(h * ν) / (k * T ^ 2)) T := by
  apply ((hasDerivAt_const T (h * ν)).div ((hasDerivAt_id T).const_mul k)
    (mul_pos hk hT).ne').congr_deriv
  dsimp
  field_simp
  ring

/-- Einstein's thermal derivative for positive `h, c, k, ν, T`: the Planck density has both
particle and wave contributions. No derivative identity outside this physical domain is asserted. -/
theorem hasDerivAt_planckDensity {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (planckDensity h c k ν)
      ((h * ν * planckDensity h c k ν T +
        c ^ 3 / (8 * Real.pi * ν ^ 2) * (planckDensity h c k ν T) ^ 2) / (k * T ^ 2)) T := by
  have hd := denom_pos hh hk hν hT
  have hx := hasDerivAt_exponent (h := h) (ν := ν) hk hT
  apply ((hasDerivAt_const T (8 * Real.pi * h * ν ^ 3 / c ^ 3)).div
    (hx.exp.sub_const 1) hd.ne').congr_deriv
  unfold planckDensity
  generalize Real.exp (h * ν / (k * T)) = e at hd ⊢
  field_simp [Real.pi_ne_zero, hd.ne']
  ring

/-- For positive `h, c, k, ν, T`, the scaled Planck derivative is the sum of the particle
and wave variance densities. This concerns the physical domain of the total density. -/
theorem planck_fluctuation {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    k * T ^ 2 * deriv (planckDensity h c k ν) T = h * ν * planckDensity h c k ν T +
      c ^ 3 / (8 * Real.pi * ν ^ 2) * (planckDensity h c k ν T) ^ 2 := by
  rw [(hasDerivAt_planckDensity hh hc hk hν hT).deriv]
  field_simp

/-- For physical `h, c, k, ν, T > 0`, the Wien density contributes only the linear particle
term. The definition is total on the reals, but this statement concerns positive inputs. -/
theorem wien_fluctuation {h c k ν T : ℝ}
    (_hh : 0 < h) (_hc : 0 < c) (hk : 0 < k) (_hν : 0 < ν) (hT : 0 < T) :
    k * T ^ 2 * deriv (wienDensity h c k ν) T = h * ν * wienDensity h c k ν T := by
  have hd := (hasDerivAt_exponent (h := h) (ν := ν) hk hT).neg.exp.const_mul
    (8 * Real.pi * h * ν ^ 3 / c ^ 3)
  simp only [Pi.neg_apply] at hd
  unfold wienDensity
  rw [hd.deriv]
  field_simp

/-- For physical `c, k, ν, T > 0`, the Rayleigh–Jeans density contributes only the quadratic
wave term. The definition, but not the physical interpretation, extends to all reals. -/
theorem rayleighJeans_fluctuation {c k ν T : ℝ}
    (hc : 0 < c) (_hk : 0 < k) (hν : 0 < ν) (_hT : 0 < T) :
    k * T ^ 2 * deriv (rayleighJeansDensity c k ν) T =
      c ^ 3 / (8 * Real.pi * ν ^ 2) * (rayleighJeansDensity c k ν T) ^ 2 := by
  have hd := ((hasDerivAt_id T).const_mul (8 * Real.pi * ν ^ 2 * k)).div_const (c ^ 3)
  simp only [id_eq, mul_one] at hd
  unfold rayleighJeansDensity
  rw [hd.deriv]
  field_simp [Real.pi_ne_zero]

/-- For positive `h, c, k, ν, T`, the physical Planck spectrum lies strictly between the
Wien and Rayleigh–Jeans spectra; no ordering of their all-real extensions is claimed. -/
theorem density_bounds {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    wienDensity h c k ν T < planckDensity h c k ν T ∧
      planckDensity h c k ν T < rayleighJeansDensity c k ν T := by
  let x := h * ν / (k * T)
  let A := 8 * Real.pi * h * ν ^ 3 / c ^ 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 0 < Real.exp x - 1 := denom_pos hh hk hν hT
  have hRJ : rayleighJeansDensity c k ν T = A / x := by
    unfold rayleighJeansDensity A x
    field_simp
  change A * Real.exp (-x) < A / (Real.exp x - 1) ∧ _
  rw [Real.exp_neg, ← div_eq_mul_inv, hRJ]
  exact ⟨div_lt_div_of_pos_left hA hd (sub_lt_self _ zero_lt_one),
    div_lt_div_of_pos_left hA hx (by linarith [Real.add_one_lt_exp hx.ne'])⟩

/-- Particle contribution to the variance density for positive `h, c, k, ν, T`:
photon energy times Planck density. On other real inputs this is only a total expression. -/
def particleTerm (h c k ν T : ℝ) : ℝ := h * ν * planckDensity h c k ν T

/-- Wave contribution to the variance density for positive `h, c, k, ν, T`:
squared Planck density divided by the continuum mode density. Real division is total. -/
def waveTerm (h c k ν T : ℝ) : ℝ :=
  c ^ 3 / (8 * Real.pi * ν ^ 2) * (planckDensity h c k ν T) ^ 2

/-- On the physical domain `h, c, k, ν, T > 0`, the wave-to-particle variance ratio equals
the mean photon occupation. This division is nondegenerate, unlike the all-real extension. -/
theorem wave_particle_ratio {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    waveTerm h c k ν T / particleTerm h c k ν T = 1 / (Real.exp (h * ν / (k * T)) - 1) := by
  have hd := denom_pos hh hk hν hT
  unfold waveTerm particleTerm planckDensity
  field_simp [Real.pi_ne_zero, hd.ne']

/-- For positive `h, c, k, ν, T`, set `x = hν/(kT)`. The particle term exceeds the wave
term when `x > log 2`; they are equal at `x = log 2`, and the wave term exceeds the particle
term when `x < log 2`. This compares the physical Planck fluctuation terms, not their total
extensions at zero. The equality is not an accuracy threshold for the Wien (`x ≫ 1`) or
Rayleigh–Jeans (`x ≪ 1`) approximation. -/
theorem fluctuation_crossover {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    let r := waveTerm h c k ν T / particleTerm h c k ν T
    let x := h * ν / (k * T)
    (r < 1 ↔ Real.log 2 < x) ∧ (r = 1 ↔ x = Real.log 2) ∧ (1 < r ↔ x < Real.log 2) := by
  dsimp only
  rw [wave_particle_ratio hh hc hk hν hT]
  have hd := denom_pos hh hk hν hT
  have ht : (0 : ℝ) < 2 := by norm_num
  rw [div_lt_one hd, div_eq_iff hd.ne', one_lt_div hd, Real.log_lt_iff_lt_exp ht,
    ← Real.exp_injective.eq_iff (a := h * ν / (k * T)) (b := Real.log 2), Real.exp_log ht,
    Real.lt_log_iff_exp_lt ht]
  constructor
  · constructor <;> intro z <;> linarith
  constructor <;> constructor <;> intro z <;> linarith

/-- Canonical mean occupation of one photon mode for `h, k, ν, T > 0`. The formula is
total for real inputs, but only the positive domain describes a thermal photon mode. -/
def occupation (h k ν T : ℝ) : ℝ := 1 / (Real.exp (h * ν / (k * T)) - 1)

/-- Continuum mode density per unit volume and frequency, counting both polarizations, for
`c, ν > 0`. The total real extension is not a mode count for a discrete cavity. -/
def modeDensity (c ν : ℝ) : ℝ := 8 * Real.pi * ν ^ 2 / c ^ 3

/-- For physical `h, k, ν, T > 0`, the scaled thermal derivative of the mean occupation `n`
is `hν n(1+n)`. No derivative claim is made about its total extension off the positive domain. -/
theorem occupation_fluctuation {h k ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    k * T ^ 2 * deriv (occupation h k ν) T =
      h * ν * occupation h k ν T * (1 + occupation h k ν T) := by
  have hd := denom_pos hh hk hν hT
  have H := (hasDerivAt_const T (1 : ℝ)).div
    ((hasDerivAt_exponent (h := h) (ν := ν) hk hT).exp.sub_const 1) hd.ne'
  change HasDerivAt (occupation h k ν) _ T at H
  rw [H.deriv]
  unfold occupation
  generalize Real.exp (h * ν / (k * T)) = e at hd ⊢
  field_simp [hd.ne']
  ring

/-- For positive `h, c, k, ν, T`, multiplying a single mode's mean and variance in energy
units by the continuum mode density gives exactly the two spectral integrands. These are
physical identities, not interpretations of the total extensions at nonpositive inputs. -/
theorem continuum_mode_moments {h c k ν T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    let n := occupation h k ν T
    planckDensity h c k ν T = modeDensity c ν * (h * ν) * n ∧
      particleTerm h c k ν T + waveTerm h c k ν T =
        modeDensity c ν * (h * ν) ^ 2 * (n + n ^ 2) := by
  have hd := denom_pos hh hk hν hT
  dsimp [particleTerm, waveTerm, planckDensity, occupation, modeDensity]
  constructor <;> field_simp [Real.pi_ne_zero, hd.ne']

/-- For physical `h, k, ν, T > 0`, let `q = exp(-hν/(kT))`. The canonical weights
`(1-q)qʲ` sum to one, their mean is the photon occupation, and their second moment minus
the squared mean is `n + n²`. No law is assigned to the all-real extension outside this domain. -/
theorem canonical_occupation_moments {h k ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    let q := Real.exp (-(h * ν / (k * T)))
    let n := occupation h k ν T
    HasSum (fun j : ℕ => (1 - q) * q ^ j) 1 ∧
      HasSum (fun j : ℕ => (1 - q) * ((j : ℝ) * q ^ j)) n ∧
      (∑' j : ℕ, (1 - q) * ((j : ℝ) ^ 2 * q ^ j)) - n ^ 2 = n + n ^ 2 := by
  let q := Real.exp (-(h * ν / (k * T)))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  have hm : occupation h k ν T = q / (1 - q) := by
    have he : Real.exp (h * ν / (k * T)) = q⁻¹ := by simp [q, Real.exp_neg]
    unfold occupation
    rw [he]
    field_simp [(sub_pos.mpr hq1).ne']
  change HasSum _ 1 ∧ HasSum _ (occupation h k ν T) ∧ _
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · convert (hasSum_geometric_of_norm_lt_one hn).mul_left (1 - q) using 1
    field_simp [(sub_pos.mpr hq1).ne']
  · convert (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - q) using 1
    field_simp [(sub_pos.mpr hq1).ne']
  · rw [((hasSum_sq_mul_geometric_of_norm_lt_one hn).mul_left (1 - q)).tsum_eq]
    field_simp [(sub_pos.mpr hq1).ne']
    ring

open MeasureTheory Filter Set
open scoped Topology

private theorem density_continuousAt {h c k ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    ContinuousAt (fun f => planckDensity h c k f T) ν := by
  unfold planckDensity
  exact (by fun_prop : ContinuousAt (fun f : ℝ => 8 * Real.pi * h * f ^ 3 / c ^ 3) ν).div
    (by fun_prop) (denom_pos hh hk hν hT).ne'

private theorem terms_continuousAt {h c k ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    ContinuousAt (fun f => particleTerm h c k f T) ν ∧
      ContinuousAt (fun f => waveTerm h c k f T) ν := by
  have hp := density_continuousAt (c := c) hh hk hν hT
  unfold particleTerm waveTerm
  exact ⟨(by fun_prop : ContinuousAt (fun f : ℝ => h * f) ν).mul hp,
    (continuousAt_const.div (by fun_prop) (by dsimp; positivity)).mul (hp.pow 2)⟩

/-- Continuum mean energy in a physical band `0 < a < b` for `h, c, k, T, V > 0`:
integrate the spectral density and multiply by the volume `V`. When `a = b`, the zero-width
extension gives zero. The oriented integral is defined on all reals, not as a cavity mode sum. -/
def bandMean (h c k V a b T : ℝ) : ℝ := V * ∫ f in a..b, planckDensity h c k f T

/-- Continuum energy variance in a physical band `0 < a < b` for `h, c, k, T, V > 0`.
Independent thermal photon modes motivate integrating the particle and wave variance densities
and multiplying by `V`. The zero-width extension at `a = b` gives zero; the oriented integral
is defined on all reals without a physical interpretation in general. -/
def bandVariance (h c k V a b T : ℝ) : ℝ :=
  V * ∫ f in a..b, particleTerm h c k f T + waveTerm h c k f T

/-- For `h, c, k, T, V > 0` and `0 < a ≤ b`, the variance integral splits by linearity
into its particle and wave integrals. Independent photon modes motivate the variance model for
the physical band `0 < a < b`; the proof uses linearity, not probabilistic independence.
At `a = b` the identity extends to zero width, where the band mean and variance both vanish. -/
theorem bandVariance_split {h c k V a b T : ℝ}
    (hh : 0 < h) (_hc : 0 < c) (hk : 0 < k) (_hV : 0 < V) (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    bandVariance h c k V a b T = V * (∫ f in a..b, particleTerm h c k f T) +
      V * (∫ f in a..b, waveTerm h c k f T) := by
  have hf {f : ℝ} (hf : f ∈ uIcc a b) : 0 < f := ha.trans_le ((uIcc_of_le hab ▸ hf).1)
  unfold bandVariance
  rw [intervalIntegral.integral_add, mul_add]
  · exact ContinuousOn.intervalIntegrable fun f hmem =>
      (terms_continuousAt hh hk (hf hmem) hT).1.continuousWithinAt
  · exact ContinuousOn.intervalIntegrable fun f hmem =>
      (terms_continuousAt hh hk (hf hmem) hT).2.continuousWithinAt

private theorem hasDerivAt_bandIntegral {h c k a b T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) :
    HasDerivAt (fun t => ∫ f in a..b, planckDensity h c k f t)
      ((∫ f in a..b, particleTerm h c k f T + waveTerm h c k f T) / (k * T ^ 2)) T := by
  let F (t f : ℝ) := planckDensity h c k f t
  have hs : ContDiffOn ℝ 1 F.uncurry (Ioi 0 ×ˢ Icc a b) := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 8 * Real.pi * h * p.2 ^ 3 / c ^ 3 /
      (Real.exp (h * p.2 / (k * p.1)) - 1)) _
    apply ContDiffOn.div (by fun_prop)
    · apply ContDiffOn.sub _ (by fun_prop)
      apply ContDiffOn.exp
      apply ContDiffOn.div (by fun_prop) (by fun_prop)
      exact fun p hp => (mul_pos hk hp.1).ne'
    · exact fun p hp => (denom_pos hh hk (ha.trans_le hp.2.1) hp.1).ne'
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (s := Ioc a b)
    (Ioi_mem_nhds hT) isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hs
  have hi : IntegrableOn (fun f => fderiv ℝ (fun t => F t f) T) (Ioc a b) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    have hj := ContDiffOn.fderiv_left (f := F) (n := 0) isOpen_Ioi hs
    have hmap : MapsTo (fun f => (T, f)) (Icc a b) (Ioi 0 ×ˢ Icc a b) :=
      fun f hf => ⟨hT, hf⟩
    exact hj.continuousOn.comp (f := fun f => (T, f))
      (continuous_const.prodMk continuous_id).continuousOn hmap
  simp_rw [intervalIntegral.integral_of_le hab]
  apply hd.hasDerivAt.congr_deriv
  rw [ContinuousLinearMap.integral_apply hi, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro f hf
  exact (hasDerivAt_planckDensity hh hc hk (ha.trans hf.1) hT).deriv

/-- For `h, c, k, V, T > 0` and fixed `0 < a ≤ b`, the scaled temperature derivative of
the band mean equals the band variance. The physical band has `0 < a < b`. At `a = b` the
identity extends to zero width: both the band mean and variance vanish for every temperature. -/
theorem band_fluctuation {h c k V a b T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (_hV : 0 < V) (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    k * T ^ 2 * deriv (bandMean h c k V a b) T = bandVariance h c k V a b T := by
  have hd := (hasDerivAt_bandIntegral hh hc hk ha hab hT).const_mul V
  unfold bandMean bandVariance
  rw [hd.deriv]
  field_simp

private theorem tendsto_band_average {F : ℝ → ℝ} {ν V : ℝ} (hν : 0 < ν) (hV : 0 < V)
    (hF : ∀ f, 0 < f → ContinuousAt F f) :
    Tendsto (fun δ => (V * ∫ f in ν..ν + δ, F f) / (V * δ)) (𝓝[>] 0) (𝓝 (F ν)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (a := ν) (b := ν)
    (IntervalIntegrable.refl (f := F)) (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hF ν hν)
    (hF ν hν)
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx : Ioi (0 : ℝ) ⊆ {0}ᶜ))
  simpa [div_eq_mul_inv, hV.ne', mul_assoc, mul_left_comm, mul_comm] using ht

/-- In a positive volume `V` at fixed positive `h, c, k, ν, T`, shrink the continuum band
`[ν,ν+δ]` from the right. The mean and variance per `Vδ` approach the Planck density and its
particle-plus-wave variance density. No finite-width equality or limit at nonphysical inputs
to the total expressions is assumed. -/
theorem narrow_band_limits {h c k V ν T : ℝ}
    (hh : 0 < h) (_hc : 0 < c) (hk : 0 < k) (hV : 0 < V) (hν : 0 < ν) (hT : 0 < T) :
    Tendsto (fun δ => bandMean h c k V ν (ν + δ) T / (V * δ)) (𝓝[>] 0)
        (𝓝 (planckDensity h c k ν T)) ∧
      Tendsto (fun δ => bandVariance h c k V ν (ν + δ) T / (V * δ)) (𝓝[>] 0)
        (𝓝 (particleTerm h c k ν T + waveTerm h c k ν T)) := by
  refine ⟨tendsto_band_average hν hV (fun f hf => density_continuousAt hh hk hf hT),
    tendsto_band_average hν hV (fun f hf => ?_)⟩
  have ht := terms_continuousAt (c := c) hh hk hf hT
  exact ht.1.add ht.2

/-- In a positive volume `V`, for `c > 0` and `0 < a < b`, the continuum number of modes
in `[a,b]` is proportional to `b³-a³` and strictly exceeds the left-endpoint rectangle.
This compares continuum integrals, not integer counts or the nonphysical all-real extension. -/
theorem band_mode_count {c V a b : ℝ} (hc : 0 < c) (hV : 0 < V) (ha : 0 < a) (hab : a < b) :
    V * (∫ f in a..b, modeDensity c f) = V * (8 * Real.pi / (3 * c ^ 3)) * (b ^ 3 - a ^ 3) ∧
      V * modeDensity c a * (b - a) < V * (∫ f in a..b, modeDensity c f) := by
  have hd (f : ℝ) : HasDerivAt (fun x : ℝ => (8 * Real.pi / (3 * c ^ 3)) * x ^ 3)
      (modeDensity c f) f := by
    apply ((hasDerivAt_pow 3 f).const_mul _).congr_deriv
    unfold modeDensity
    norm_num
    ring
  have hi : Continuous (modeDensity c) := by unfold modeDensity; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.intervalIntegrable ..)]
  constructor
  · ring
  · unfold modeDensity
    have he : 0 < V * (8 * Real.pi / (3 * c ^ 3)) * (b - a) ^ 2 * (b + 2 * a) := by
      have := sub_pos.mpr hab
      have := ha.trans hab
      positivity
    apply sub_pos.mp
    convert he using 1
    ring

/-- **Energy fluctuations of black-body radiation.** Einstein's black-body energy fluctuation
formula, the Wien and Rayleigh–Jeans identities, and its finite-band and narrow-band continuum
interpretations. The constants `h`, `c`, `k`, frequency and temperature are positive;
differentiation varies temperature only.

The independent canonical continuum model is specified at the level of its first two cumulants. A
photon mode has energy quantum `ε f = h * f` and canonical mean occupation
`n f T = 1 / (exp (h * f / (k * T)) - 1)`. Its mean energy and energy variance are `modeMean f T`
and `modeVariance f T`, respectively. The two band hypotheses replace sums of these mode moments by
integrals against the continuum mode density `g`, including both polarizations. Variance additivity
is the assumed moment-level consequence of mode independence. This moment model does not specify a
microscopic probability space or the discrete spectrum of a finite cavity. The hypotheses apply to
every positive finite band, so they also apply to the shrinking bands in the two right-hand limits.
Multiplying the left-endpoint integrand by a positive bandwidth is an approximation, not an exact
finite-band formula.

Sources: A. Einstein, *Zum gegenwärtigen Stande des Strahlungsproblems*, Physikalische
Zeitschrift 10 (1909), 185–193; English translation DOI: 10.1515/9780691272184-010.
S. Varró, *Einstein's fluctuation formula. A historical overview*, Fluctuation and Noise
Letters 6 (2006), R11–R46, DOI: 10.1142/S0219477506003379, arXiv:quant-ph/0611023v1,
Eqs. (3), (5), (10)–(14) and the differential mode count after (14).
F. E. Irons, *Reappraising Einstein's 1909 application of fluctuation theory to Planckian
radiation*, American Journal of Physics 72 (2004), 1059–1067, DOI: 10.1119/1.1767098.
The finite-band integrals and right-hand limits are the continuum refinements of the spectral
formula. -/
theorem blackBody_energy_fluctuations (h c k : ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) :
    let ρ : ℝ → ℝ → ℝ := planckDensity h c k
    let ρW : ℝ → ℝ → ℝ := fun ν T =>
      (8 * Real.pi * h * ν ^ 3 / c ^ 3) * Real.exp (-(h * ν / (k * T)))
    let ρRJ : ℝ → ℝ → ℝ := fun ν T => 8 * Real.pi * ν ^ 2 * k * T / c ^ 3
    let g : ℝ → ℝ := fun f => 8 * Real.pi * f ^ 2 / c ^ 3
    let ε : ℝ → ℝ := fun f => h * f
    let n : ℝ → ℝ → ℝ := fun f T => 1 / (Real.exp (h * f / (k * T)) - 1)
    let modeMean : ℝ → ℝ → ℝ := fun f T => ε f * n f T
    let modeVariance : ℝ → ℝ → ℝ := fun f T => ε f ^ 2 * n f T * (1 + n f T)
    let fluctuation : ℝ → ℝ → ℝ := fun f T =>
      h * f * ρ f T + c ^ 3 / (8 * Real.pi * f ^ 2) * (ρ f T) ^ 2
    (∀ (ν T : ℝ), 0 < ν → 0 < T →
      (DifferentiableAt ℝ (ρ ν) T ∧
        k * T ^ 2 * deriv (ρ ν) T = fluctuation ν T) ∧
      (DifferentiableAt ℝ (ρW ν) T ∧
        k * T ^ 2 * deriv (ρW ν) T = h * ν * ρW ν T) ∧
      (DifferentiableAt ℝ (ρRJ ν) T ∧
        k * T ^ 2 * deriv (ρRJ ν) T =
          c ^ 3 / (8 * Real.pi * ν ^ 2) * (ρRJ ν T) ^ 2)) ∧
    ∀ (T V : ℝ), 0 < T → 0 < V → ∀ (bandMean bandVariance : ℝ → ℝ → ℝ),
      (∀ (a b : ℝ), 0 < a → a < b →
        bandMean a b = V * ∫ f in a..b, g f * modeMean f T) →
      (∀ (a b : ℝ), 0 < a → a < b →
        bandVariance a b = V * ∫ f in a..b, g f * modeVariance f T) →
      (∀ (a b : ℝ), 0 < a → a < b →
        bandMean a b = V * ∫ f in a..b, ρ f T ∧
        bandVariance a b = V * ∫ f in a..b, fluctuation f T) ∧
      ∀ (ν : ℝ), 0 < ν →
        Tendsto (fun δ : ℝ => bandMean ν (ν + δ) / (V * δ))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (ρ ν T)) ∧
        Tendsto (fun δ : ℝ => bandVariance ν (ν + δ) / (V * δ))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (fluctuation ν T)) := by
  dsimp only
  refine ⟨fun ν T hν hT => ⟨⟨(hasDerivAt_planckDensity hh hc hk hν hT).differentiableAt,
      planck_fluctuation hh hc hk hν hT⟩, ⟨?_, wien_fluctuation hh hc hk hν hT⟩,
      ⟨by fun_prop, rayleighJeans_fluctuation hc hk hν hT⟩⟩, fun T V hT hV bm bv hm hv => ?_⟩
  · have hx : DifferentiableAt ℝ (fun t : ℝ => h * ν / (k * t)) T :=
      (differentiableAt_const _).div ((differentiableAt_id).const_mul k) (mul_pos hk hT).ne'
    exact hx.neg.exp.const_mul _
  have hband : ∀ a b : ℝ, 0 < a → a < b →
      bm a b = V * ∫ f in a..b, planckDensity h c k f T ∧
      bv a b = V * ∫ f in a..b, (h * f * planckDensity h c k f T +
        c ^ 3 / (8 * Real.pi * f ^ 2) * (planckDensity h c k f T) ^ 2) := by
    intro a b ha hab
    have hpos : ∀ f ∈ Set.uIcc a b, 0 < f := fun f hf =>
      ha.trans_le (by rw [Set.uIcc_of_le hab.le] at hf; exact hf.1)
    refine ⟨?_, ?_⟩
    · rw [hm a b ha hab]
      congr 1
      refine intervalIntegral.integral_congr fun f hf => ?_
      have hf0 := hpos f hf
      have hd := denom_pos hh hk hf0 hT
      simp only [planckDensity]
      field_simp [hd.ne', hc.ne']
    · rw [hv a b ha hab]
      congr 1
      refine intervalIntegral.integral_congr fun f hf => ?_
      have hf0 := hpos f hf
      have hd := denom_pos hh hk hf0 hT
      simp only [planckDensity]
      generalize Real.exp (h * f / (k * T)) = e at hd ⊢
      field_simp [hd.ne', hc.ne', hf0.ne', Real.pi_ne_zero]
  refine ⟨hband, fun ν hν => ⟨?_, ?_⟩⟩
  · refine (narrow_band_limits hh hc hk hV hν hT).1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [(hband ν (ν + δ) hν (by linarith [Set.mem_Ioi.mp hδ])).1]
    rfl
  · refine (narrow_band_limits hh hc hk hV hν hT).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [(hband ν (ν + δ) hν (by linarith [Set.mem_Ioi.mp hδ])).2]
    rfl

end

end Domains.Chemistry.Thermodynamics.BlackBodyEnergyFluctuations
