/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multinomial air-travel transport operator

Cities `j : Fin V` have populations `N j > 0` and `w j l ≥ 0` is the number of
passengers per unit time travelling on the direct connection `j → l`
(`w j j = 0`). For a time step `dt > 0` with `∑ l, w j l * dt ≤ N j` for every
`j`, the per-step travel probability is `p j l = w j l * dt / N j`.

For a compartment `m` (susceptible, latent, infectious, recovered, …) let
`X j m` be its size in city `j`, with `∑ m, X j m = N j`. In one step, each of
the `X j m` individuals independently travels to city `l` with probability
`p j l` or stays with probability `1 - ∑ l, p j l`, so the outgoing counts
`(ξ j m l) l` are multinomial with `X j m` trials. The stochastic transport
operator is the net balance `Ω j m = ∑ l, (ξ l m j - ξ j m l)`.

The multinomial law is stated here as an explicit probability mass function on
`Fin V → ℕ` (destination counts, with the staying count `n - ∑ l, k l` left
implicit), following the `Measure.sum` of Dirac measures pattern of
`ProbabilityTheory.geometricMeasure`; Mathlib has no multinomial distribution.
Finiteness of the compartment index and measurability of the counts are the
source's standard conditions, supplied via `Fintype M` and `HasLaw`.

Sources: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron, A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and
containment interventions", PLoS Medicine 4(1) (2007) e13, Methods, "The Model",
https://doi.org/10.1371/journal.pmed.0040013.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Notation
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AirTravelTransportOperatorWanted

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory

/-- Per-step travel probability `p j l = w j l * dt / N j`. -/
noncomputable def travelProb {V : ℕ} (w : Fin V → Fin V → ℝ) (N : Fin V → ℕ)
    (dt : ℝ) (j l : Fin V) : ℝ :=
  w j l * dt / (N j : ℝ)

/-- Multinomial probability mass function on destination counts `k : Fin V → ℕ`
for `n` trials with destination probabilities `p`, with the staying count
`n - ∑ l, k l` and staying probability `1 - ∑ l, p l` left implicit. -/
noncomputable def multinomialPMF {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (k : Fin V → ℕ) : ℝ :=
  let s := ∑ l, k l
  let stay := 1 - ∑ l, p l
  if s ≤ n then (n.factorial : ℝ) / (((n - s).factorial : ℝ) * ∏ l, ((k l).factorial : ℝ))
    * stay ^ (n - s) * ∏ l, p l ^ k l
  else 0

/-- Multinomial law on `Fin V → ℕ` for `n` trials with destination probabilities
`p`, as a sum of Dirac measures weighted by `multinomialPMF`. -/
noncomputable def multinomialLaw {V : ℕ} (n : ℕ) (p : Fin V → ℝ) :
    Measure (Fin V → ℕ) :=
  Measure.sum (fun k => ENNReal.ofReal (multinomialPMF n p k) • Measure.dirac k)

/-- Stochastic transport operator: the net balance
`Ω j m ω = ∑ l, (ξ l m j ω - ξ j m l ω)` of incoming minus outgoing travellers
of compartment `m` for city `j`. -/
noncomputable def transportOperator {V : ℕ} {M Ω : Type*}
    (xi : Fin V → M → Fin V → Ω → ℕ) (j : Fin V) (m : M) (ω : Ω) : ℝ :=
  ∑ l, ((xi l m j ω : ℝ) - (xi j m l ω : ℝ))

/-- **Multinomial air-travel transport operator.** With the setup above, and each
outgoing-count vector multinomial with `X j m` trials: the outgoing counts have
mean `w j l * dt * X j m / N j` (travellers carry the prevalence of their city
of origin), variance `X j m * p * (1 - p)` and covariance `-X j m * p l * p k`
for `l ≠ k`; the expected transport operator is
`dt * ∑ l, (w l j * X l m / N l - w j l * X j m / N j)`; summing over
compartments, the expected population change of city `j` is
`dt * ∑ l, (w l j - w j l)`; under symmetric traffic every city is conserved in
expectation; and the total population is conserved exactly, pointwise in `ω`.

Source: Colizza et al. (2007), Methods, "The Model". -/
theorem_wanted transport_moments {V : ℕ} {M Ω : Type*} [Fintype M]
    [MeasurableSpace Ω] (N : Fin V → ℕ) (w : Fin V → Fin V → ℝ) (dt : ℝ)
    (X : Fin V → M → ℕ) (hN : ∀ j, 0 < N j)
    (hw_nonneg : ∀ j l, 0 ≤ w j l) (hw_diag : ∀ j, w j j = 0)
    (hdt : 0 < dt) (hcap : ∀ j, ∑ l, w j l * dt ≤ (N j : ℝ))
    (hX : ∀ j, ∑ m, X j m = N j) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xi : Fin V → M → Fin V → Ω → ℕ)
    (hlaw : ∀ j m, HasLaw (fun ω l => xi j m l ω)
      (multinomialLaw (X j m) (fun l => travelProb w N dt j l)) μ) :
    (∀ j m l, μ[fun ω => ((xi j m l ω : ℕ) : ℝ)]
        = w j l * dt * (X j m : ℝ) / (N j : ℝ))
    ∧ (∀ j m l, Var[fun ω => ((xi j m l ω : ℕ) : ℝ); μ]
        = (X j m : ℝ) * travelProb w N dt j l * (1 - travelProb w N dt j l))
    ∧ (∀ j m l k, l ≠ k →
        cov[fun ω => ((xi j m l ω : ℕ) : ℝ), fun ω => ((xi j m k ω : ℕ) : ℝ); μ]
        = -((X j m : ℝ) * travelProb w N dt j l * travelProb w N dt j k))
    ∧ (∀ j m, μ[transportOperator xi j m]
        = dt * ∑ l, (w l j * (X l m : ℝ) / (N l : ℝ)
          - w j l * (X j m : ℝ) / (N j : ℝ)))
    ∧ (∀ j, (∑ m, μ[transportOperator xi j m])
        = dt * ∑ l, (w l j - w j l))
    ∧ ((∀ j l, w j l = w l j) →
        ∀ j, (∑ m, μ[transportOperator xi j m]) = 0)
    ∧ (∀ ω, (∑ j, ∑ m, transportOperator xi j m ω) = 0)

end WantedExt.Biology.Epidemiology.AirTravelTransportOperatorWanted
