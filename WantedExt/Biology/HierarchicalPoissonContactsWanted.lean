/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Hierarchical Poisson model of survey contacts
-/

@[expose] public section

namespace WantedExt.Biology.HierarchicalPoissonContactsWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The four locations at which survey contacts are reported. -/
inductive ContactLocation
  | home | work | school | other
  deriving DecidableEq

instance : Fintype ContactLocation :=
  ⟨{.home, .work, .school, .other}, by intro L; cases L <;> simp⟩

/-- Orthogonal adjacency along either age axis, with no wraparound at the boundary. -/
def ageCellAdjacent {K : ℕ} (c d : Fin K × Fin K) : Prop :=
  (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val)) ∨
    (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val))

/-- A cell itself and its up to four orthogonal neighbors in the finite age grid. -/
noncomputable def ageCellNeighborhood {K : ℕ} (c : Fin K × Fin K) : Finset (Fin K × Fin K) := by
  classical
  exact Finset.univ.filter fun d => d = c ∨ ageCellAdjacent c d

/-- Household, work and school exposure including background contacts; other exposure is one.
`Fin 2` represents binary attendance, and natural household counts include zero. -/
def contactExposure (ν : ℕ) (w s : Fin 2) (δH δW δS : ℝ≥0) : ContactLocation → ℝ≥0
  | .home => ν + δH
  | .work => w.val + δW
  | .school => s.val + δS
  | .other => 1

/-- The four Poisson means, with a common individual sociability factor. -/
def contactMean (σ : ℝ≥0) (rates : ContactLocation → ℝ≥0)
    (ν : ℕ) (w s : Fin 2) (δH δW δS : ℝ≥0) (L : ContactLocation) : ℝ≥0 :=
  σ * rates L * contactExposure ν w s δH δW δS L

/-- **Hierarchical Poisson model of location-specific contact counts.**
For a finite survey and a positive number of age groups, there is a fixed-parameter
probability law of conditionally independent Poisson counts. Its home, work, school and
other means are respectively `σ λH (ν + δH)`, `σ λW (w + δW)`, `σ λS (s + δS)` and
`σ λO`. Sociabilities and rates are positive, cohabitant counts are natural, attendance
is binary, and backgrounds are nonnegative. `Fin K` relabels ages `1, …, K`.

The log-rate prior averages hyperparameters over the cell and its available orthogonal
neighbors. The statement also records integrable counts with these expectations, the
affine home expectation for every cohabitant count, background work and school
expectations on a day without attendance, and cancellation of sociability in ratios.
Ratios use real totalized division, so the cancellation also holds at zero denominators.
Neighboring log-rates contain both cells' hyperparameters with positive averaging
coefficients, expressing coupling along both age axes. No distribution for the
hyperparameters or sociability is specified: the law is conditional on their fixed
values, and no marginal independence or quantitative smoothness bound is asserted.

Source: K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152
countries using contact surveys and demographic data", PLoS Computational Biology
13(9) (2017), e1005697, Materials and methods, "Hierarchical model of POLYMOD contact
data", Eq. (1), and Results, "Contact patterns at home".
https://doi.org/10.1371/journal.pcbi.1005697. -/
theorem_wanted hierarchical_poisson_contacts (K n : ℕ) (hK : 0 < K)
    (a : Fin n → Fin K) (σ : Fin n → ℝ≥0) (hσ : ∀ i, 0 < σ i)
    (ν : Fin n → Fin K → ℕ) (w s : Fin n → Fin 2) (δH δW δS : ℝ≥0)
    (rates : ContactLocation → Fin K × Fin K → ℝ≥0) (hrates : ∀ L c, 0 < rates L c)
    (ε : ContactLocation → Fin K × Fin K → ℝ)
    (hprior : ∀ L c, Real.log (rates L c : ℝ) =
      (∑ d ∈ ageCellNeighborhood c, ε L d) / (ageCellNeighborhood c).card) :
    let μ := fun (t : ℝ≥0) (i : Fin n) (α : Fin K) (L : ContactLocation) =>
      contactMean t (fun M => rates M (a i, α)) (ν i α) (w i) (s i) δH δW δS L
    ∃ P : Measure ((Fin n × Fin K × ContactLocation) → ℕ),
      IsProbabilityMeasure P ∧
      iIndepFun (fun j x => x j) P ∧
      (∀ i α L, HasLaw (fun x => x (i, α, L)) (poissonMeasure (μ (σ i) i α L)) P) ∧
      (∀ i α L, Integrable (fun x => (x (i, α, L) : ℝ)) P ∧
        (∫ x, (x (i, α, L) : ℝ) ∂P) = (μ (σ i) i α L : ℝ)) ∧
      (∀ i α m,
        (∫ k : ℕ, (k : ℝ) ∂poissonMeasure
          (contactMean (σ i) (fun L => rates L (a i, α)) m (w i) (s i) δH δW δS .home)) =
          (σ i : ℝ) * (rates .home (a i, α) : ℝ) * m +
            (σ i : ℝ) * (rates .home (a i, α) : ℝ) * δH) ∧
      (∀ i α, w i = 0 → s i = 0 →
        (∫ x, (x (i, α, ContactLocation.work) : ℝ) ∂P) =
          (σ i : ℝ) * (rates .work (a i, α) : ℝ) * δW ∧
        (∫ x, (x (i, α, ContactLocation.school) : ℝ) ∂P) =
          (σ i : ℝ) * (rates .school (a i, α) : ℝ) * δS) ∧
      (∀ i α β L M,
        (μ (σ i) i α L : ℝ) / (μ (σ i) i β M : ℝ) =
          (μ 1 i α L : ℝ) / (μ 1 i β M : ℝ)) ∧
      (∀ c : Fin K × Fin K, c ∈ ageCellNeighborhood c ∧
        1 ≤ (ageCellNeighborhood c).card ∧ (ageCellNeighborhood c).card ≤ 5) ∧
      (∀ (L : ContactLocation) (c d : Fin K × Fin K), ageCellAdjacent c d →
        c ∈ ageCellNeighborhood d ∧ d ∈ ageCellNeighborhood c ∧
        ∀ e ∈ ({c, d} : Finset (Fin K × Fin K)),
          0 < (1 / ((ageCellNeighborhood e).card : ℝ)) ∧
          Real.log (rates L e : ℝ) =
            (ε L c + ε L d +
              ∑ q ∈ ((ageCellNeighborhood e).erase c).erase d, ε L q) /
                (ageCellNeighborhood e).card)

end WantedExt.Biology.HierarchicalPoissonContactsWanted
