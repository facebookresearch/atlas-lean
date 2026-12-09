/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace WantedExt.Biology.LowestExposureVaccinationWanted

open Filter
open scoped BigOperators

/-- Fixed parameters of the multigroup SIR model with a leaky vaccine. -/
structure Params (n : ℕ) where
  population : Fin (n + 1) → ℝ
  contact : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  susceptibility : Fin (n + 1) → ℝ
  infectivity : Fin (n + 1) → ℝ
  recovery : ℝ
  leakiness : ℝ

/-- The population, contact, and vaccine assumptions, including a nonzero contact row. -/
structure Params.Valid {n : ℕ} (P : Params n) : Prop where
  population_pos : ∀ j, 0 < P.population j
  population_sum : ∑ j, P.population j = 1
  contact_irreducible : P.contact.IsIrreducible
  no_zero_row : ∀ j, ∃ k, 0 < P.contact j k
  susceptibility_pos : ∀ j, 0 < P.susceptibility j
  infectivity_pos : ∀ j, 0 < P.infectivity j
  susceptibility_first : P.susceptibility 0 = 1
  infectivity_first : P.infectivity 0 = 1
  recovery_pos : 0 < P.recovery
  leakiness_pos : 0 < P.leakiness
  leakiness_lt_one : P.leakiness < 1

/-- The transmission coefficients `D_jk = σ_j η_k C_jk / N_k`. -/
noncomputable def Params.transmission {n : ℕ} (P : Params n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun j k => P.susceptibility j * P.infectivity k * P.contact j k / P.population k

/-- The exposure index `e_j = σ_j ∑ k, C_jk η_k`. -/
noncomputable def Params.exposure {n : ℕ} (P : Params n) (j : Fin (n + 1)) : ℝ :=
  P.susceptibility j * ∑ k, P.contact j k * P.infectivity k

/-- The library's next-generation number with `F = β D` and `V = γ Id`. -/
noncomputable def Params.reproductionNumber {n : ℕ} (P : Params n) (β : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (β • P.transmission) (P.recovery • 1)

/-- Vaccination before the outbreak, with total coverage `v`. -/
def AdmissibleAllocation {n : ℕ} (P : Params n) (v : ℝ)
    (a : Fin (n + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ a j ∧ a j ≤ P.population j) ∧ ∑ j, a j = v

/-- The feasible final-size equations for vanishing initial infection. -/
def IsFinalSize {n : ℕ} (P : Params n) (β : ℝ)
    (a z : Fin (n + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ z j ∧ z j ≤ P.population j) ∧
    ∀ j, P.population j - z j =
      (P.population j - a j) *
          Real.exp (-(β / P.recovery * ∑ k, P.transmission j k * z k)) +
        a j * Real.exp (-(P.leakiness * β / P.recovery *
          ∑ k, P.transmission j k * z k))

/-- The attack rate is the sum of the infected population fractions. -/
noncomputable def attackRate {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, z j

/-- Fill each group before the next, with clipping at zero and its population size. -/
noncomputable def lowestExposureFirst {n : ℕ} (P : Params n) (v : ℝ)
    (j : Fin (n + 1)) : ℝ :=
  min (P.population j) (max 0 (v - ∑ k, if k < j then P.population k else 0))

/-- Lowest-exposure-first vaccination is asymptotically optimal for the multigroup SIR
model with leaky vaccine: its excess attack rate, relative to survivors under an optimal
allocation, is `O(exp(-c R₀))` for some `c > 0`. Only transmission `β` varies; all model
parameters and total coverage are fixed. Groups are indexed from zero and sorted by exposure;
the clipped prefix formula includes ties, zero coverage, and full coverage.

The epidemic final size is specified as the greatest feasible root in the componentwise order,
selecting the outbreak branch reached from vanishing positive initial infection rather than
an arbitrary root of the final-size equations. This multigroup vaccinated relation extends
the scalar relation in `MathlibExt.Biology.Epidemiology.SIR.IsSolution.final_size_eq`.
The optimizing allocation may depend on `β`. The limit `R₀ → ∞` is expressed by `β → ∞`
together with divergence of the library's next-generation number.

Sources: N. Gavish and G. Katriel, "Optimal vaccination at high reproductive numbers:
sharp transitions and counterintuitive allocations", Proc. R. Soc. B 289 (2022), 20221525,
https://doi.org/10.1098/rspb.2022.1525; arXiv:2202.03909,
https://doi.org/10.48550/arXiv.2202.03909, Section 2, Theorem 1, Sections 5.2–5.3,
and Appendix A. For each fixed admissible allocation, the survivor fraction divided by the
sum of vaccinated and unvaccinated exponential survivor terms is `1 + O(exp(-c β))` for some
`c > 0`. For positive coverage, the greedy allocation has the same expansion with only the
vaccinated survivor terms in the denominator. The two-term expansion corrects the source's
printed vaccinated-only lemma for arbitrary allocations. -/
theorem_wanted lowestExposureFirst_asymptotically_optimal
    (n : ℕ) (P : Params n) (hP : P.Valid) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hordered : Monotone P.exposure)
    (z : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hfinal : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      IsGreatest {w | IsFinalSize P β a w} (z β a))
    (aOpt : ℝ → Fin (n + 1) → ℝ)
    (hopt_admissible : ∀ β, 0 < β → AdmissibleAllocation P v (aOpt β))
    (hopt : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      attackRate (z β (aOpt β)) ≤ attackRate (z β a)) :
    AdmissibleAllocation P v (lowestExposureFirst P v) ∧
      Tendsto P.reproductionNumber atTop atTop ∧
      (∃ c : ℝ, 0 < c ∧
        Asymptotics.IsBigO atTop
          (fun β => (attackRate (z β (lowestExposureFirst P v)) -
            attackRate (z β (aOpt β))) / (1 - attackRate (z β (aOpt β))))
          (fun β => Real.exp (-(c * P.reproductionNumber β)))) ∧
      (∀ a : Fin (n + 1) → ℝ, AdmissibleAllocation P v a →
        ∃ c : ℝ, 0 < c ∧
          Asymptotics.IsBigO atTop
            (fun β => (1 - attackRate (z β a)) /
              (∑ j, (a j * Real.exp (-(P.leakiness * β / P.recovery * P.exposure j)) +
                (P.population j - a j) *
                  Real.exp (-(β / P.recovery * P.exposure j)))) - 1)
            (fun β => Real.exp (-(c * β)))) ∧
      (0 < v → ∃ c : ℝ, 0 < c ∧
        Asymptotics.IsBigO atTop
          (fun β => (1 - attackRate (z β (lowestExposureFirst P v))) /
            (∑ j, lowestExposureFirst P v j *
              Real.exp (-(P.leakiness * β / P.recovery * P.exposure j))) - 1)
          (fun β => Real.exp (-(c * β))))

end WantedExt.Biology.LowestExposureVaccinationWanted
