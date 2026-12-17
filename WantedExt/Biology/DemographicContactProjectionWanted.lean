/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Demographic projection of location-specific contact matrices -/

@[expose] public section

namespace WantedExt.Biology.DemographicContactProjectionWanted

open scoped BigOperators

/-- Household population ratios $h_{a,\alpha} / P_a$, with the population of the individual's age in
the denominator (real division, $x / 0 = 0$). -/
noncomputable def populationRatio {Age : Type*} (P : Age → ℝ)
    (h : Matrix Age Age ℝ) : Matrix Age Age ℝ :=
  fun a α => h a α / P a

/-- The imputed household age matrix: $P_a \sum_d w_d\, h^d_{a,\alpha} / P^d_a$, the target's age
proportion $P_a$ times the weighted sum, with donor weights $w_d$, of the donors' population ratios
$h^d_{a,\alpha} / P^d_a$ (real division, $x / 0 = 0$: a donor term with $P^d_a = 0$ is $0$). -/
noncomputable def imputedHousehold {Age Donor : Type*} [Fintype Donor]
    (P : Age → ℝ) (PDonor : Donor → Age → ℝ)
    (hDonor : Donor → Matrix Age Age ℝ) (weights : Donor → ℝ) : Matrix Age Age ℝ :=
  fun a α => P a * ∑ d, weights d * populationRatio (PDonor d) (hDonor d) a α

/-- A household age matrix $h$ is exact for age proportions $P$ when some finite population of
$N \ge 1$ individuals, each with an age group and a household, has $P_a$ equal to the fraction of
individuals of age $a$ and $h_{a,\alpha}$ equal to the number of ordered pairs of distinct
individuals of the same household with ages $a$ and $\alpha$, divided by the number of individuals
of age $a$ (real division, $x / 0 = 0$: $h_{a,\alpha} = 0$ when no individual has age $a$). -/
def ExactHousehold {Age : Type*} [DecidableEq Age]
    (P : Age → ℝ) (h : Matrix Age Age ℝ) : Prop :=
  ∃ (N : ℕ) (age : Fin N → Age) (household : Fin N → ℕ), 0 < N ∧
    (∀ a, P a = ((Finset.univ.filter (fun i => age i = a)).card : ℝ) / N) ∧
    (∀ a α, h a α =
      ((Finset.univ.filter (fun ij : Fin N × Fin N =>
        age ij.1 = a ∧ age ij.2 = α ∧ ij.1 ≠ ij.2 ∧
          household ij.1 = household ij.2)).card : ℝ) /
        ((Finset.univ.filter (fun i => age i = a)).card : ℝ))

/-- Demographic projection of home, work, school and other-location contacts for finitely
many age groups. Population proportions are positive and normalized; participation and
enrolment are rates in `[0, 1]`. Positive student and participating-worker totals and a
positive pupil–teacher conversion factor make both school normalizations meaningful.

If household observations are missing, use a normalized nonnegative weighted mean of donor
population ratios and recover household means by multiplying by `P a`. The source z-scores
the nine socio-demographic indicators and uses pairwise Euclidean distances between the
standardized profiles. This statement allows arbitrary `targetIndicators` and `donorIndicators`
profiles and an arbitrary `distance` that is nonnegative on the target–donor pairs, including
the source's nine-dimensional z-scored Euclidean case. The `weightRule` assigns weights from
those distances; only the distance-to-weight rule and bootstrap selection are left unspecified
in this formalization.

Work and school mixing are symmetric self-outer-products. Their ranks are at most one,
and equal one when the corresponding profile is nonzero. Other-location contacts agree with
the reference contacts when the age distributions agree. An exact household matrix satisfies
reciprocity, its summed form, and proportionality to the age distribution when every household
row has the same sum. This proportionality is the criterion used in selecting among bootstrap
weightings; the bootstrap selection algorithm is left unspecified.

Source: K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152 countries
using contact surveys and demographic data", PLoS Computational Biology 13(9) (2017),
e1005697, Materials and methods, Eqs. (2)–(9), and Validation,
https://doi.org/10.1371/journal.pcbi.1005697. -/
public theorem_wanted demographicContactProjection
    (Age Donor Indicator : Type*) [Fintype Age] [DecidableEq Age] [Fintype Donor]
    (lambdaH lambdaW lambdaS lambdaO : Matrix Age Age ℝ) (PRef P : Age → ℝ)
    (observedHousehold : Option (Matrix Age Age ℝ))
    (PDonor : Donor → Age → ℝ) (hDonor : Donor → Matrix Age Age ℝ)
    (targetIndicators : Indicator → ℝ) (donorIndicators : Donor → Indicator → ℝ)
    (distance : (Indicator → ℝ) → (Indicator → ℝ) → ℝ)
    (weightRule : (Donor → ℝ) → Donor → ℝ) (weights : Donor → ℝ)
    (w e : Age → ℝ) (C : ℝ)
    (hP : ∀ a, 0 < P a) (hPRef : ∀ a, 0 < PRef a)
    (hPSum : ∑ a, P a = 1) (hPRefSum : ∑ a, PRef a = 1)
    (hDonorP : ∀ d a, 0 < PDonor d a)
    (hDonorPSum : ∀ d, ∑ a, PDonor d a = 1)
    (hDistances : ∀ d, 0 ≤ distance targetIndicators (donorIndicators d))
    (hWeightsFromDistances :
      weights = weightRule (fun d => distance targetIndicators (donorIndicators d)))
    (hWeights : ∀ d, 0 ≤ weights d) (hWeightsSum : ∑ d, weights d = 1)
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (he : ∀ a, 0 ≤ e a ∧ e a ≤ 1)
    (hC : 0 < C) (hStudents : 0 < ∑ a, P a * e a)
    (hWorkers : 0 < ∑ a, P a * w a) :
    ∃ (h Pi W : Matrix Age Age ℝ) (s : Age → ℝ) (nt : ℝ) (t q : Age → ℝ)
      (S μH μW μS μO μ : Matrix Age Age ℝ),
      h = observedHousehold.getD (imputedHousehold P PDonor hDonor weights) ∧
      (∀ a α, Pi a α = h a α / P a) ∧
      (observedHousehold = none →
        ∀ a α, Pi a α = ∑ d, weights d * populationRatio (PDonor d) (hDonor d) a α) ∧
      (∀ a α, μH a α = lambdaH a α * h a α) ∧
      (∀ a α, W a α = w a * w α) ∧
      (∀ a α, μW a α = lambdaW a α * W a α * (P α / PRef α)) ∧
      (∀ a, s a = P a * e a) ∧
      nt = C * ∑ a, s a ∧
      (∀ a, t a = P a * nt * w a) ∧
      (0 < ∑ a, s a) ∧ (0 < ∑ a, t a) ∧
      (∀ a, q a = s a / (∑ i, s i) + t a / (∑ i, t i)) ∧
      (∀ a α, S a α = q a * q α) ∧
      (∀ a α, μS a α = lambdaS a α * (P α / PRef α) * S a α) ∧
      (∀ a α, μO a α = lambdaO a α * (P α / PRef α)) ∧
      μ = μH + μW + μS + μO ∧
      W = Matrix.vecMulVec w w ∧ S = Matrix.vecMulVec q q ∧
      W.IsSymm ∧ S.IsSymm ∧
      W.rank ≤ 1 ∧ S.rank ≤ 1 ∧
      (w ≠ 0 → W.rank = 1) ∧ (q ≠ 0 → S.rank = 1) ∧
      (P = PRef → μO = lambdaO) ∧
      (ExactHousehold P h →
        (∀ a α, P a * h a α = P α * h α a) ∧
        (∀ a, ∑ α, P α * h α a = P a * ∑ α, h a α) ∧
        (∀ k : ℝ, (∀ a, ∑ α, h a α = k) →
          ∀ a, ∑ α, P α * h α a = k * P a))

end WantedExt.Biology.DemographicContactProjectionWanted
