/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cross-sectional Ct-value likelihood for daily infection probabilities

Hay et al., *Estimating epidemiologic dynamics from cross-sectional viral load distributions*,
Science 373 (2021), eabh0635, Methods, “Single cross section model” and “Multiple cross sections
model” (doi:10.1126/science.abh0635). A randomly sampled test has a continuous Ct reading on
`[0, limit)` or one discrete negative outcome. A detected reading contributes a **density**, not
the probability of a singleton. We take the age-specific detection probabilities as inputs:
they may include a decline in detectability in addition to truncation of the Ct distribution.

An age index `a : Fin A` means `a.val + 1` days since infection. On a fixed day the incidence
vector `π` has nonnegative entries of total mass at most one; the remaining mass cannot produce
a positive test. Across test days `incidenceWindow` uses a single calendar-time curve. Conditional
on detection, a common positive multiplier of the curve cancels. This does not imply that every
pair of nonproportional curves has distinguishable Ct distributions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Epidemiology

/-- An age-specific Ct observation model: at infection age `a.val + 1`, the probability of
being detectable is `φₐ ∈ [0,1]`; given detection the density `pₐ` is nonnegative and integrable
on `S = [0, limit)`, with `∫_S pₐ = 1`. Values of `pₐ` outside `S` are never observed. -/
structure CtAssay (A : ℕ) where
  /-- The upper, excluded endpoint of the observable interval `[0, limit)`. -/
  limit : ℝ
  /-- Detection probability `φₐ` at each infection age, including any loss of detectability. -/
  detect : Fin A → Icc (0 : ℝ) 1
  /-- Ct density `pₐ(x)` conditional on detection, used only for `0 ≤ x < limit`. -/
  density : Fin A → ℝ → ℝ
  density_nonneg : ∀ a x, x ∈ Ico 0 limit → 0 ≤ density a x
  density_integrable : ∀ a, IntegrableOn (density a) (Ico 0 limit)
  integral_density : ∀ a, ∫ x in Ico 0 limit, density a x = 1

namespace CtAssay

/-- Truncation of a raw age-specific density `gₐ`: on `S = [0, b)`, set
`pₐ(x) = gₐ(x) / ∫_S gₐ`. Only nonnegativity, integrability and positive mass on `S` are needed;
`φₐ` is the supplied detection probability, not necessarily the truncation mass. -/
def ofUnnormalized {A : ℕ} (b : ℝ) (φ : Fin A → Icc (0 : ℝ) 1) (g : Fin A → ℝ → ℝ)
    (hg : ∀ a x, x ∈ Ico 0 b → 0 ≤ g a x) (hi : ∀ a, IntegrableOn (g a) (Ico 0 b))
    (hm : ∀ a, 0 < ∫ x in Ico 0 b, g a x) : CtAssay A where
  limit := b
  detect := φ
  density a x := g a x / ∫ y in Ico 0 b, g a y
  density_nonneg a x hx := div_nonneg (hg a x hx) (hm a).le
  density_integrable a := (hi a).div_const _
  integral_density a := by rw [integral_div, div_self (hm a).ne']

/-- Probability of a detectable result on the testing day: `q = ∑ₐ πₐ φₐ`, where `πₐ` is the
probability of infection `a.val + 1` days before testing. -/
def detectionMass {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) : ℝ := ∑ a, π a * (K.detect a : ℝ)

/-- The joint density of detection and Ct: `m(x) = ∑ₐ πₐ φₐ pₐ(x)` for `0 ≤ x < limit`,
and `m(x) = 0` elsewhere. Its integral is the detection probability, not in general one. -/
def detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) : ℝ → ℝ :=
  (Ico 0 K.limit).indicator fun x => ∑ a, (π a * (K.detect a : ℝ)) * K.density a x

/-- A full sample contributes `m(x)` for `x < limit` and the single negative mass `1 - q`
for `x ≥ limit`. All codes at or above the limit denote the same outcome. -/
def observationFactor {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) (x : ℝ) : ℝ :=
  if x < K.limit then K.detectedDensity π x else 1 - K.detectionMass π

/-- For independent uniform sampling on one test day the likelihood is `∏ᵢ f(Xᵢ)`, where
`f(Xᵢ)` is the positive Ct density below the limit or the negative mass at or above it. -/
def likelihood {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → ℝ) : ℝ := ∏ i, K.observationFactor π (X i)

/-- Density given detection: `h(x) = m(x) / q` when `q > 0`. At `q = 0` the quotient is zero
by convention and is not a conditional probability density. -/
def conditionalDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (x : ℝ) : ℝ := K.detectedDensity π x / K.detectionMass π

/-- The likelihood for `n` independent detected readings `Xᵢ ∈ [0, limit)` is
`∏ᵢ (m(Xᵢ) / q)` at positive detection mass `q`. The empty product is one. -/
def positiveLikelihood {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → Ico 0 K.limit) : ℝ :=
  ∏ i, K.conditionalDensity π (X i)

/-- With nonnegative incidence, the detection mass `∑ₐ πₐ φₐ` is nonnegative. -/
theorem detectionMass_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) : 0 ≤ K.detectionMass π :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hπ a) (K.detect a).property.1

/-- With nonnegative incidence of total mass at most one, detection has probability at most one. -/
theorem detectionMass_le_one {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (ht : ∑ a, π a ≤ 1) :
    K.detectionMass π ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) ht
  exact mul_le_of_le_one_right (hπ a) (K.detect a).property.2

/-- The joint density of detection and Ct is nonnegative for nonnegative incidence. -/
theorem detectedDensity_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (x : ℝ) : 0 ≤ K.detectedDensity π x := by
  by_cases hx : x ∈ Ico 0 K.limit
  · rw [detectedDensity, indicator_of_mem hx]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (hπ a) (K.detect a).property.1) (K.density_nonneg a x hx)
  · simp [detectedDensity, hx]

/-- The joint Ct density is integrable, being a finite mixture of integrable densities on
`[0, limit)`, extended by zero. -/
theorem integrable_detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    Integrable (K.detectedDensity π) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact integrable_finsetSum _ fun a _ => (K.density_integrable a).const_mul _

/-- The continuous part of the test law has total mass `∫ m = ∑ₐ πₐ φₐ = q`. -/
theorem integral_detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    ∫ x, K.detectedDensity π x = K.detectionMass π := by
  unfold detectedDensity detectionMass
  rw [integral_indicator measurableSet_Ico,
    integral_finsetSum _ (fun a _ => (K.density_integrable a).const_mul (π a * (K.detect a : ℝ)))]
  simp only [integral_const_mul, K.integral_density, mul_one]

/-- Total probability: integrated detectable Ct density plus the negative atom is one. -/
theorem total_probability {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    (∫ x, K.detectedDensity π x) + (1 - K.detectionMass π) = 1 := by
  rw [K.integral_detectedDensity, add_comm, sub_add_cancel]

/-- Every sample likelihood is nonnegative for an admissible incidence vector. -/
theorem likelihood_nonneg {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (ht : ∑ a, π a ≤ 1) (X : Fin n → ℝ) :
    0 ≤ K.likelihood π X := by
  apply Finset.prod_nonneg
  intro i _
  unfold observationFactor
  split
  · exact K.detectedDensity_nonneg π hπ _
  · exact sub_nonneg.mpr (K.detectionMass_le_one π hπ ht)

/-- The conditional Ct density is nonnegative for nonnegative incidence. -/
theorem conditionalDensity_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (x : ℝ) :
    0 ≤ K.conditionalDensity π x :=
  div_nonneg (K.detectedDensity_nonneg π hπ x) (K.detectionMass_nonneg π hπ)

/-- Dividing the integrable Ct density by the constant `q` preserves integrability. -/
theorem integrable_conditionalDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    Integrable (K.conditionalDensity π) :=
  (K.integrable_detectedDensity π).div_const _

/-- For nonnegative incidence the conditional Ct density integrates to one exactly when the
conditioning event has positive mass. At zero mass its integral is zero. -/
theorem integral_conditionalDensity_eq_one_iff {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) :
    (∫ x, K.conditionalDensity π x) = 1 ↔ 0 < K.detectionMass π := by
  simp only [conditionalDensity, integral_div, K.integral_detectedDensity]
  rcases (K.detectionMass_nonneg π hπ).eq_or_lt with h | h
  · simp [← h]
  · simp [div_self h.ne', h]

/-- The positives-only product is `∏ᵢ m(Xᵢ) / qⁿ`; for `q > 0` it is the sampling likelihood
conditional on all `n` observations being detectable. -/
theorem positiveLikelihood_eq_div_pow {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → Ico 0 K.limit) :
    K.positiveLikelihood π X = (∏ i, K.detectedDensity π (X i)) / K.detectionMass π ^ n := by
  simp [positiveLikelihood, conditionalDensity, Finset.prod_div_distrib]

/-- A positive rescaling of incidence cancels in the density conditional on detection. For a
probabilistic interpretation both incidence vectors must be admissible and `q > 0`. -/
theorem conditionalDensity_rescale {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    K.conditionalDensity (fun a => c * π a) x = K.conditionalDensity π x := by
  by_cases hx : x ∈ Ico 0 K.limit
  · simp only [conditionalDensity, detectedDensity, indicator_of_mem hx, detectionMass]
    simp only [mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
  · simp [conditionalDensity, detectedDensity, hx]

/-- Detectable readings alone cannot distinguish two admissible positive scalar multiples of
incidence: the entire conditional likelihood is invariant under `π ↦ cπ` for `c > 0`. -/
theorem positiveLikelihood_rescale {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    {c : ℝ} (hc : 0 < c) (X : Fin n → Ico 0 K.limit) :
    K.positiveLikelihood (fun a => c * π a) X = K.positiveLikelihood π X := by
  simp only [positiveLikelihood, K.conditionalDensity_rescale π hc]

/-- Incidence on the days preceding test day `t`: component `a : Fin A` is `π(t - (a+1))`. -/
def incidenceWindow {A : ℕ} (incidence : ℤ → ℝ) (t : ℤ) (a : Fin A) : ℝ :=
  incidence (t - (a.val + 1 : ℤ))

/-- For independent cross-sections on days `tⱼ`, the likelihood is `∏ⱼ Lⱼ`, where day `j`
uses its own `nⱼ` observations and the incidence probabilities `π(tⱼ - a)`, `1 ≤ a ≤ A`. -/
def multiDayLikelihood {A : ℕ} (K : CtAssay A)
    {T : ℕ} (incidence : ℤ → ℝ) (days : Fin T → ℤ) (size : Fin T → ℕ)
    (X : (j : Fin T) → Fin (size j) → ℝ) : ℝ :=
  ∏ j, K.likelihood (incidenceWindow incidence (days j)) (X j)

/-- For independent positives-only cross-sections the likelihood is `∏ⱼ L₊ⱼ`, each day using
`π(tⱼ - a)` and its own detection probability `qⱼ` (positive on sampled days). -/
def multiDayPositiveLikelihood {A : ℕ} (K : CtAssay A)
    {T : ℕ} (incidence : ℤ → ℝ) (days : Fin T → ℤ)
    (size : Fin T → ℕ) (X : (j : Fin T) → Fin (size j) → Ico 0 K.limit) : ℝ :=
  ∏ j, K.positiveLikelihood (incidenceWindow incidence (days j)) (X j)

end CtAssay
end Epidemiology
