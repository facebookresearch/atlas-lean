/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physiological age, division hazard, and the Euler–Lotka equation

A cell of speed `v` reaches age `a` after time `a/v`. The newborn speed law is
independent of the parent speed. The age density is extended by zero outside its
active interval, which can have either a finite right endpoint or no endpoint.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Model (A+V), Eqs. (5)–(11).
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Domains.Biology.Demography.AgingRateVariability

/-- The active physiological ages, including zero but not a finite terminal age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, §2.2.1, Eq. (6). -/
def ageDomain (last : Option ℝ) : Set ℝ :=
  match last with
  | none => Ici 0
  | some L => Ico 0 L

/-- The integral of the division hazard from birth to physiological age `a`.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (9). -/
noncomputable def accumulated (B : ℝ → ℝ) (a : ℝ) : ℝ := ∫ s in (0 : ℝ)..a, B s

/-- Division hazard per unit physiological age. The divergent integral ensures
that division eventually occurs. Off the active domain the function is only an
ambient representative and is not evaluated by the division-age density.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, §2.2.1, Eq. (6). -/
structure Hazard where
  last : Option ℝ
  rate : ℝ → ℝ
  last_pos : ∀ L, last = some L → 0 < L
  nonneg : ∀ a ∈ ageDomain last, 0 ≤ rate a
  continuousOn : ContinuousOn rate (ageDomain last)
  divergent : Tendsto (accumulated rate) (match last with
    | none => atTop
    | some L => 𝓝[<] L) atTop

/-- The probability of surviving without division up to age `a` in the active domain.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (9) and Lemma 7. -/
noncomputable def survival (B : ℝ → ℝ) (a : ℝ) : ℝ := Real.exp (-accumulated B a)

/-- The division-age density is hazard times survival on the active domain,
and zero at negative ages and at or beyond a finite terminal age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (9). -/
noncomputable def divisionDensity (last : Option ℝ) (B : ℝ → ℝ) (a : ℝ) : ℝ := by
  classical
  exact (ageDomain last).indicator (fun a => B a * survival B a) a

/-- The law with the source's division-age density with respect to Lebesgue measure.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (9)–(11). -/
noncomputable def divisionLaw (h : Hazard) : Measure ℝ :=
  volume.withDensity (fun a => ENNReal.ofReal (divisionDensity h.last h.rate a))

/-- An independent newborn speed is drawn from a continuous density on a compact
subset of the strictly positive reals. We do not require the density to be
positive at each point of its declared rate domain.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (5), (7)–(8). -/
structure SpeedDensity where
  domain : Set ℝ
  compact : IsCompact domain
  pos : domain ⊆ Ioi 0
  density : ℝ → ℝ
  continuousOn : ContinuousOn density domain
  nonneg : ∀ v ∈ domain, 0 ≤ density v
  integrable : IntegrableOn density domain
  normalized : (∫ v in domain, density v) = 1

/-- The probability measure of newborn speeds, with the density restricted to
its declared compact domain.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (7). -/
noncomputable def speedLaw (r : SpeedDensity) : Measure ℝ :=
  (volume.restrict r.domain).withDensity fun v => ENNReal.ofReal (r.density v)

/-- The normalized newborn speed density gives a probability law supported in
its declared compact set. In particular the law sees no zero speeds.

Derived here using the Lebesgue integral normalization of the density.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (7)–(8). -/
theorem speedLaw_probability (r : SpeedDensity) :
    IsProbabilityMeasure (speedLaw r) ∧ ∀ᵐ v ∂(speedLaw r), v ∈ r.domain := by
  have h := ae_restrict_mem (μ := volume) r.compact.isClosed.measurableSet
  have hnonneg : 0 ≤ᵐ[volume.restrict r.domain] r.density := h.mono r.nonneg
  constructor
  · constructor
    unfold speedLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal r.integrable hnonneg, r.normalized, ENNReal.ofReal_one]
  · exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The mean of a speed law, including the constant-speed Dirac reference.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (8), (10). -/
noncomputable def meanSpeed (ν : Measure ℝ) : ℝ := ∫ v, v ∂ν

/-- The variance around that mean. The speed laws in the comparison have compact support.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorem 5. -/
noncomputable def speedVariance (ν : Measure ℝ) : ℝ := ∫ v, (v - meanSpeed ν) ^ 2 ∂ν

/-- The physical division-time law, the image of the independent age and speed
pair under `a/v`. This expression is used with a strictly positive speed law;
Lean's totalized quotient at speed zero is not a division-time model.

Derived here to reuse the renewal formulation of Euler–Lotka.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (5), (7), (11). -/
noncomputable def divisionTimeLaw (h : Hazard) (ν : Measure ℝ) : Measure ℝ :=
  Measure.map (fun z : ℝ × ℝ => z.1 / z.2) ((divisionLaw h).prod ν)

/-- The discounted factor for one individual speed at a fixed physiological age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (10)–(11). -/
noncomputable def discountAt (growth age speed : ℝ) : ℝ := Real.exp (-(growth * age / speed))

/-- The age Laplace transform at an individual speed, without the two-daughter factor.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (10). -/
noncomputable def ageTransform (h : Hazard) (growth speed : ℝ) : ℝ :=
  ∫ a, discountAt growth a speed ∂(divisionLaw h)

/-- The Euler–Lotka characteristic function for two daughters per division.

Derived here as twice the Laplace transform of the physical division time.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (10)–(11) and Lemma 7. -/
noncomputable def characteristic (h : Hazard) (ν : Measure ℝ) (growth : ℝ) : ℝ :=
  2 * mgf id (divisionTimeLaw h ν) (-growth)

/-- A positive Malthus parameter solves the characteristic equation.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (10)–(11) and Lemma 7. -/
def IsMalthus (h : Hazard) (ν : Measure ℝ) (growth : ℝ) : Prop :=
  0 < growth ∧ characteristic h ν growth = 1

/-- For nonzero birth amplitude the characteristic equation is exactly the
exponential solution condition for the birth renewal integral.

Derived here by reusing `EulerLotka.renewal_exp_iff` at reproduction factor two.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (11) and Lemma 7. -/
theorem characteristic_iff_renewal (h : Hazard) (ν : Measure ℝ) (growth c : ℝ) (hc : c ≠ 0) :
    (∀ t, c * Real.exp (growth * t) = 2 *
      ∫ a, c * Real.exp (growth * (t - a)) ∂(divisionTimeLaw h ν)) ↔
      characteristic h ν growth = 1 :=
  MathlibExt.Biology.Epidemiology.EulerLotka.renewal_exp_iff _ 2 hc

/-- The mean-preserving affine speed of an individual under spread `α`.
At zero, the whole speed distribution collapses to the mean.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12), proof of Proposition 8. -/
noncomputable def scaleSpeed (m α v : ℝ) : ℝ := m + α * (v - m)

/-- The speed law at spread `α`. A pushforward also handles the Dirac limit at
`α=0`, where the printed density with its `1/α` is not used.

Derived here by rewriting the change of variables in Eq. (12).

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12). -/
noncomputable def spreadLaw (ν : Measure ℝ) (α : ℝ) : Measure ℝ :=
  Measure.map (scaleSpeed (meanSpeed ν) α) ν

/-- The law at full spread is unchanged. This holds including atomic laws.

Derived here since the affine map is the identity at spread one.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12). -/
@[simp] theorem spreadLaw_one (ν : Measure ℝ) : spreadLaw ν 1 = ν := by
  unfold spreadLaw
  have h : scaleSpeed (meanSpeed ν) 1 = id := by
    funext v
    simp [scaleSpeed]
  rw [h, Measure.map_id]

/-- At zero spread the whole law is the Dirac mass at its mean. No density or
nonzero variance is required for this limit value.

Derived here by mapping a probability law through the constant affine map.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12). -/
@[simp] theorem spreadLaw_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    spreadLaw ν 0 = Measure.dirac (meanSpeed ν) := by
  unfold spreadLaw
  have h : scaleSpeed (meanSpeed ν) 0 = (fun _ => meanSpeed ν) := by
    funext v
    simp [scaleSpeed]
  rw [h, Measure.map_const]
  simp

/-- Affine spreading preserves the expected speed. The integrability assumption
is automatic for the source's compact speed law.

Derived here by the integral image-measure formula.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12). -/
theorem meanSpeed_spreadLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ)
    (hi : Integrable id ν) : meanSpeed (spreadLaw ν α) = meanSpeed ν := by
  have hmeas : Measurable (scaleSpeed (meanSpeed ν) α) := by
    unfold scaleSpeed
    fun_prop
  have hc : Integrable (fun v : ℝ => α * (v - meanSpeed ν)) ν :=
    (hi.sub (integrable_const _)).const_mul _
  unfold spreadLaw
  change (∫ v : ℝ, id v ∂(Measure.map (scaleSpeed (meanSpeed ν) α) ν)) = _
  rw [integral_map hmeas.aemeasurable continuous_id.aestronglyMeasurable]
  change (∫ v, meanSpeed ν + α * (v - meanSpeed ν) ∂ν) = _
  have hi' : Integrable (fun v : ℝ => v) ν := hi
  rw [integral_add (integrable_const _) hc, integral_const_mul,
    integral_sub hi' (integrable_const _)]
  simp [meanSpeed]

/-- The centered second moment after spreading is `α²` times the original one.
This is valid for a point-mass law and at `α=0`, without division by `α`.

Derived here by squaring the centered affine map before integration.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12) and Theorem 5. -/
theorem speedVariance_spreadLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ)
    (hi : Integrable id ν) : speedVariance (spreadLaw ν α) = α ^ 2 * speedVariance ν := by
  have hmeas : Measurable (scaleSpeed (meanSpeed ν) α) := by
    unfold scaleSpeed
    fun_prop
  have hc : Continuous (fun v : ℝ => (v - meanSpeed ν) ^ 2) := by fun_prop
  rw [speedVariance, meanSpeed_spreadLaw ν α hi, spreadLaw,
    integral_map hmeas.aemeasurable hc.aestronglyMeasurable]
  have he : (fun v : ℝ => (scaleSpeed (meanSpeed ν) α v - meanSpeed ν) ^ 2) =
      fun v => α ^ 2 * (v - meanSpeed ν) ^ 2 := by
    funext v
    unfold scaleSpeed
    ring
  change (∫ v, (scaleSpeed (meanSpeed ν) α v - meanSpeed ν) ^ 2 ∂ν) = _
  rw [he, integral_const_mul]
  rfl

/-- A compact positive speed interval containing the law stays positive for
spreads between zero and one, including the collapsed reference law.

Derived here because the rescaled speed is a convex combination.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (12). -/
theorem scaleSpeed_mem_Icc {m α v lo hi : ℝ} (hm : m ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hα : α ∈ Icc (0 : ℝ) 1) : scaleSpeed m α v ∈ Icc lo hi := by
  have h₁ := mul_nonneg hα.1 (sub_nonneg.mpr hv.1)
  have h₂ := mul_nonneg hα.1 (sub_nonneg.mpr hv.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hm.1)
  have h₄ := mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hm.2)
  rcases hm with ⟨hm₁, hm₂⟩
  rcases hv with ⟨hv₁, hv₂⟩
  constructor <;> unfold scaleSpeed <;> nlinarith only [h₁, h₂, h₃, h₄]

/-- The population PDE and incoming daughter flux, for a classical density on
time `t ≥ 0` and active physiological ages. The speed itself stays fixed between
divisions. Values of the density outside the age and speed domains are not used.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Model (A+V) and Eqs. (5)–(7). -/
def IsPopulationSolution (h : Hazard) (r : SpeedDensity) (n : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let D := ageDomain h.last
  (∀ t ≥ 0, ∀ a ∈ D, ∀ v ∈ r.domain,
    0 ≤ n t a v ∧ ∃ dt da : ℝ,
      HasDerivWithinAt (fun s => n s a v) dt (Ici 0) t ∧
      HasDerivWithinAt (fun s => n t s v) da D a ∧
      dt + v * da + v * h.rate a * n t a v = 0) ∧
  ∀ t ≥ 0, ∀ v ∈ r.domain,
    let flux := fun z : ℝ × ℝ => z.2 * h.rate z.1 * n t z.1 z.2
    IntegrableOn flux (D ×ˢ r.domain) (volume.prod volume) ∧
    v * n t 0 v = 2 * r.density v * ∫ z in (D ×ˢ r.domain), flux z ∂(volume.prod volume)

end Domains.Biology.Demography.AgingRateVariability
