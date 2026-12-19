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
on `S = [0, limit)`, with `∫_S pₐ = 1`. Values of `pₐ` outside `S` are never observed.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
structure CtAssay (A : ℕ) where
  /-- The upper, excluded endpoint of the observable interval `[0, limit)`.

  Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
  limit : ℝ
  /-- Detection probability `φₐ` at each infection age, including any loss of detectability.

  Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
  detect : Fin A → Icc (0 : ℝ) 1
  /-- Ct density `pₐ(x)` conditional on detection, used only for `0 ≤ x < limit`.

  Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
  density : Fin A → ℝ → ℝ
  density_nonneg : ∀ a x, x ∈ Ico 0 limit → 0 ≤ density a x
  density_integrable : ∀ a, IntegrableOn (density a) (Ico 0 limit)
  integral_density : ∀ a, ∫ x in Ico 0 limit, density a x = 1

namespace CtAssay

/-- On `S = [0, b)`, normalize the raw age-specific density by `pₐ(x) = gₐ(x) / ∫_S gₐ`.
Hay et al. use a Gumbel density; the same construction here applies to any `gₐ` nonnegative
and integrable on `S` with positive integral. The detection probability `φₐ` is supplied
separately and need not equal the truncation mass.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
def ofUnnormalized {A : ℕ} (b : ℝ) (φ : Fin A → Icc (0 : ℝ) 1) (g : Fin A → ℝ → ℝ)
    (hg : ∀ a x, x ∈ Ico 0 b → 0 ≤ g a x) (hi : ∀ a, IntegrableOn (g a) (Ico 0 b))
    (hm : ∀ a, 0 < ∫ x in Ico 0 b, g a x) : CtAssay A where
  limit := b
  detect := φ
  density a x := g a x / ∫ y in Ico 0 b, g a y
  density_nonneg a x hx := div_nonneg (hg a x hx) (hm a).le
  density_integrable a := (hi a).div_const _
  integral_density a := by rw [integral_div, div_self (hm a).ne']

/-- The weighted sum `q = ∑ₐ πₐ φₐ` is defined for all real weights. If `πₐ ≥ 0` and
`∑ₐ πₐ ≤ 1`, `πₐ` is the infection probability `a.val + 1` days before testing, and `q` is
the probability of a detectable test.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
def detectionMass {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) : ℝ := ∑ a, π a * (K.detect a : ℝ)

/-- Set `m(x) = ∑ₐ πₐ φₐ pₐ(x)` on `0 ≤ x < limit` and `m(x) = 0` elsewhere.
For `πₐ ≥ 0` and `∑ₐ πₐ ≤ 1`, this is the joint density of detection and Ct. Its integral
is the probability of detection, not generally one.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
def detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) : ℝ → ℝ :=
  (Ico 0 K.limit).indicator fun x => ∑ a, (π a * (K.detect a : ℝ)) * K.density a x

/-- Use the weighted Ct density `m(x)` for `x < limit` and `1 - q` for `x ≥ limit`,
where `q = ∑ₐ πₐ φₐ`. For `πₐ ≥ 0` and `∑ₐ πₐ ≤ 1`, these are respectively the density
of a detectable reading and the mass of the single negative outcome; all codes at or above the
limit denote that outcome.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model” and
“Multiple cross sections model” (negative-test factor). -/
def observationFactor {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) (x : ℝ) : ℝ :=
  if x < K.limit then K.detectedDensity π x else 1 - K.detectionMass π

/-- Form the product `∏ᵢ f(Xᵢ)`, using the weighted Ct density below the limit and the
complement of the detection mass at or above it. For `πₐ ≥ 0` and `∑ₐ πₐ ≤ 1` this is the
likelihood for independent uniform sampling on one day.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model” and
“Multiple cross sections model” (negative-test factor). -/
def likelihood {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → ℝ) : ℝ := ∏ i, K.observationFactor π (X i)

/-- The quotient `h(x) = m(x) / q` is the density given detection when `πₐ ≥ 0`,
`∑ₐ πₐ ≤ 1`, and the detection mass `q = ∑ₐ πₐ φₐ` is positive. At `q = 0` the quotient is
zero by convention, not a conditional probability density.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
def conditionalDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (x : ℝ) : ℝ := K.detectedDensity π x / K.detectionMass π

/-- Form `∏ᵢ (m(Xᵢ) / q)` for readings `Xᵢ ∈ [0, limit)`, where `m` is the weighted
Ct density and `q` its integral. For `πₐ ≥ 0`, `∑ₐ πₐ ≤ 1`, and `q > 0`, this is the likelihood
for `n` independent readings given detection. The empty product is one.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
def positiveLikelihood {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → Ico 0 K.limit) : ℝ :=
  ∏ i, K.conditionalDensity π (X i)

/-- Derived here: `∑ₐ πₐ φₐ ≥ 0` if every `πₐ ≥ 0`. No upper bound on the sum is
needed for this inequality; interpreting the sum as a detection probability also requires
`∑ₐ πₐ ≤ 1` for the incidence weights. -/
theorem detectionMass_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) : 0 ≤ K.detectionMass π :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hπ a) (K.detect a).property.1

/-- Derived here: for `πₐ ≥ 0` and `∑ₐ πₐ ≤ 1`, the detection probability
`∑ₐ πₐ φₐ` is at most one. -/
theorem detectionMass_le_one {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (ht : ∑ a, π a ≤ 1) :
    K.detectionMass π ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) ht
  exact mul_le_of_le_one_right (hπ a) (K.detect a).property.2

/-- Derived here: the mixture `m(x)` is nonnegative for `πₐ ≥ 0`. Interpreting it as
the joint density of detection and Ct also requires `∑ₐ πₐ ≤ 1`. -/
theorem detectedDensity_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (x : ℝ) : 0 ≤ K.detectedDensity π x := by
  by_cases hx : x ∈ Ico 0 K.limit
  · rw [detectedDensity, indicator_of_mem hx]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (hπ a) (K.detect a).property.1) (K.density_nonneg a x hx)
  · simp [detectedDensity, hx]

/-- Derived here: the mixture `m` is integrable for any real incidence weights, as a
finite sum of integrable functions on `[0, limit)` extended by zero. It represents the joint
density of detection and Ct for `πₐ ≥ 0` and `∑ₐ πₐ ≤ 1`. -/
theorem integrable_detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    Integrable (K.detectedDensity π) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact integrable_finsetSum _ fun a _ => (K.density_integrable a).const_mul _

/-- Derived here: `∫ m = ∑ₐ πₐ φₐ = q` for all real incidence weights. For `πₐ ≥ 0`
and `∑ₐ πₐ ≤ 1`, this is the mass of the continuous part of the test law. -/
theorem integral_detectedDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    ∫ x, K.detectedDensity π x = K.detectionMass π := by
  unfold detectedDensity detectionMass
  rw [integral_indicator measurableSet_Ico,
    integral_finsetSum _ (fun a _ => (K.density_integrable a).const_mul (π a * (K.detect a : ℝ)))]
  simp only [integral_const_mul, K.integral_density, mul_one]

/-- Derived here: `∫ m + (1 - q) = 1` for arbitrary real incidence weights. When
`πₐ ≥ 0` and `∑ₐ πₐ ≤ 1`, the two terms are the probability of detection and the probability
of a negative test. The algebraic identity itself does not require those bounds. -/
theorem total_probability {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    (∫ x, K.detectedDensity π x) + (1 - K.detectionMass π) = 1 := by
  rw [K.integral_detectedDensity, add_comm, sub_add_cancel]

/-- Derived here: the full-sample likelihood is nonnegative when `πₐ ≥ 0` and
`∑ₐ πₐ ≤ 1`. -/
theorem likelihood_nonneg {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (ht : ∑ a, π a ≤ 1) (X : Fin n → ℝ) :
    0 ≤ K.likelihood π X := by
  apply Finset.prod_nonneg
  intro i _
  unfold observationFactor
  split
  · exact K.detectedDensity_nonneg π hπ _
  · exact sub_nonneg.mpr (K.detectionMass_le_one π hπ ht)

/-- Derived here: `m(x) / q ≥ 0` for `πₐ ≥ 0`, including the totalized quotient at
`q = 0`. It is a conditional test density when also `∑ₐ πₐ ≤ 1` and `q > 0`. -/
theorem conditionalDensity_nonneg {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (x : ℝ) :
    0 ≤ K.conditionalDensity π x :=
  div_nonneg (K.detectedDensity_nonneg π hπ x) (K.detectionMass_nonneg π hπ)

/-- Derived here: `m / q` is integrable for all real incidence weights, even when
`q = 0` and the quotient is zero. Its conditional test-density interpretation requires `πₐ ≥ 0`,
`∑ₐ πₐ ≤ 1`, and `q > 0`. -/
theorem integrable_conditionalDensity {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ) :
    Integrable (K.conditionalDensity π) :=
  (K.integrable_detectedDensity π).div_const _

/-- Derived here: for `πₐ ≥ 0`, `∫ (m / q) = 1` exactly when `q > 0`; at `q = 0`
the integral is zero. For incidence probabilities one also requires `∑ₐ πₐ ≤ 1`, in which
case `q > 0` is precisely the positive-probability condition for conditioning on detection. -/
theorem integral_conditionalDensity_eq_one_iff {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) :
    (∫ x, K.conditionalDensity π x) = 1 ↔ 0 < K.detectionMass π := by
  simp only [conditionalDensity, integral_div, K.integral_detectedDensity]
  rcases (K.detectionMass_nonneg π hπ).eq_or_lt with h | h
  · simp [← h]
  · simp [div_self h.ne', h]

/-- The product of the `n` quotients equals `∏ᵢ m(Xᵢ) / qⁿ` for all real incidence
weights. When `πₐ ≥ 0`, `∑ₐ πₐ ≤ 1`, and `q > 0`, this is the sampling likelihood conditional
on observing only detectable readings.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Single cross section model”. -/
theorem positiveLikelihood_eq_div_pow {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    (X : Fin n → Ico 0 K.limit) :
    K.positiveLikelihood π X = (∏ i, K.detectedDensity π (X i)) / K.detectionMass π ^ n := by
  simp [positiveLikelihood, conditionalDensity, Finset.prod_div_distrib]

/-- Derived here: `m(x) / q` is unchanged by `π ↦ cπ` for `c > 0`. To compare
conditional test densities, both incidence vectors must be nonnegative with total at most one,
and `q > 0` for the original vector (hence also after rescaling). -/
theorem conditionalDensity_rescale {A : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    K.conditionalDensity (fun a => c * π a) x = K.conditionalDensity π x := by
  by_cases hx : x ∈ Ico 0 K.limit
  · simp only [conditionalDensity, detectedDensity, indicator_of_mem hx, detectionMass]
    simp only [mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
  · simp [conditionalDensity, detectedDensity, hx]

/-- Derived here: the positives-only product is invariant under `π ↦ cπ` for `c > 0`.
For the comparison of sampling likelihoods, both incidence vectors must be nonnegative with
total at most one, and the original detection mass `q` must satisfy `q > 0`. -/
theorem positiveLikelihood_rescale {A n : ℕ} (K : CtAssay A) (π : Fin A → ℝ)
    {c : ℝ} (hc : 0 < c) (X : Fin n → Ico 0 K.limit) :
    K.positiveLikelihood (fun a => c * π a) X = K.positiveLikelihood π X := by
  simp only [positiveLikelihood, K.conditionalDensity_rescale π hc]

/-- For test day `t`, component `a : Fin A` of the incidence window is `π(t - (a+1))`.
To use a window as daily infection probabilities, the entries must be nonnegative and sum
to at most one.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Multiple cross sections model”. -/
def incidenceWindow {A : ℕ} (incidence : ℤ → ℝ) (t : ℤ) (a : Fin A) : ℝ :=
  incidence (t - (a.val + 1 : ℤ))

/-- Form the product `∏ⱼ Lⱼ`, using day `j`’s `nⱼ` results and the weights `π(tⱼ - a)`
for `1 ≤ a ≤ A`. This is the likelihood of independent random cross-sections when incidence is
nonnegative and has total at most one in each testing window.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Multiple cross sections model”. -/
def multiDayLikelihood {A : ℕ} (K : CtAssay A)
    {T : ℕ} (incidence : ℤ → ℝ) (days : Fin T → ℤ) (size : Fin T → ℕ)
    (X : (j : Fin T) → Fin (size j) → ℝ) : ℝ :=
  ∏ j, K.likelihood (incidenceWindow incidence (days j)) (X j)

/-- Form the product `∏ⱼ L₊ⱼ`, using `π(tⱼ - a)` and detection mass `qⱼ` for day `j`.
For independent positives-only cross-sections, incidence must be nonnegative with total at most
one in each window, and `qⱼ > 0` on each day on which a reading is conditioned on detection.

Sources: Hay et al., *Science* (2021), PMC8527857, Methods, “Multiple cross sections model”. -/
def multiDayPositiveLikelihood {A : ℕ} (K : CtAssay A)
    {T : ℕ} (incidence : ℤ → ℝ) (days : Fin T → ℤ)
    (size : Fin T → ℕ) (X : (j : Fin T) → Fin (size j) → Ico 0 K.limit) : ℝ :=
  ∏ j, K.positiveLikelihood (incidenceWindow incidence (days j)) (X j)

end CtAssay
end Epidemiology
