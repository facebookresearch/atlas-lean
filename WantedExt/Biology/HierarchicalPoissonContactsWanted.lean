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

/-- Cells `c = (a, α)` and `d = (b, β)` of the age grid are adjacent when they differ by one
step along one age axis: `α = β` and `a + 1 = b` or `b + 1 = a`, or `a = b` and `α + 1 = β` or
`β + 1 = α`. There is no wraparound at the boundary. -/
def ageCellAdjacent {K : ℕ} (c d : Fin K × Fin K) : Prop :=
  (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val)) ∨
    (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val))

/-- The neighborhood `N(c) = {d : d = c or d is adjacent to c}` of a cell `c`: the cell itself
and its up to four orthogonal neighbors in the finite age grid. -/
noncomputable def ageCellNeighborhood {K : ℕ} (c : Fin K × Fin K) : Finset (Fin K × Fin K) := by
  classical
  exact Finset.univ.filter fun d => d = c ∨ ageCellAdjacent c d

/-- The exposure `E_L` at each location: `E_H = ν + δH` at home, `E_W = w + δW` at work,
`E_S = s + δS` at school and `E_O = 1` elsewhere, for a household count `ν ∈ ℕ` (zero
included), binary attendance `w, s ∈ Fin 2` and backgrounds `δH, δW, δS ≥ 0`. -/
def contactExposure (ν : ℕ) (w s : Fin 2) (δH δW δS : ℝ≥0) : ContactLocation → ℝ≥0
  | .home => ν + δH
  | .work => w.val + δW
  | .school => s.val + δS
  | .other => 1

/-- The Poisson mean `μ_L = σ λ_L E_L` at location `L`, for a sociability `σ`, rates `λ_L` and
the exposure `E_L` of `contactExposure`. -/
def contactMean (σ : ℝ≥0) (rates : ContactLocation → ℝ≥0)
    (ν : ℕ) (w s : Fin 2) (δH δW δS : ℝ≥0) (L : ContactLocation) : ℝ≥0 :=
  σ * rates L * contactExposure ν w s δH δW δS L

/-- **Existence and basic properties of the hierarchical Poisson contact law.**
Let `K > 0` age groups and `n` participants have ages `a_i`, sociabilities `σ_i > 0`,
cohabitant counts `ν_{i,α} ∈ ℕ`, attendances `w_i, s_i ∈ Fin 2`, backgrounds
`δH, δW, δS ≥ 0`, rates `λ^L_c > 0` and hyperparameters `ε^L_c`, with the prior
`log λ^L_c = (∑_{d ∈ N(c)} ε^L_d) / |N(c)|` for every location `L` and cell `c`. Write
`μ^L_{i,α} = σ_i λ^L_{(a_i,α)} E^L_{i,α}` (`contactMean`). Then there is a probability
measure `P` on count vectors `X^L_{i,α} ∈ ℕ` such that:

1. the counts are independent, with `X^L_{i,α} ~ Poisson(μ^L_{i,α})`;
2. each count is integrable, with `E[X^L_{i,α}] = μ^L_{i,α}`;
3. for every `m ∈ ℕ`, the Poisson law of home mean `σ_i λ^H_{(a_i,α)} (m + δH)` has mean
   `σ_i λ^H_{(a_i,α)} m + σ_i λ^H_{(a_i,α)} δH`;
4. if `w_i = s_i = 0`, then `E[X^W_{i,α}] = σ_i λ^W_{(a_i,α)} δW` and
   `E[X^S_{i,α}] = σ_i λ^S_{(a_i,α)} δS`;
5. `μ^L_{i,α} / μ^M_{i,β}` is unchanged when `σ_i` is replaced by `1` (real division with
   `x / 0 = 0`, so this also holds at zero denominators);
6. every cell `c` has `c ∈ N(c)` and `1 ≤ |N(c)| ≤ 5`;
7. for adjacent cells `c` and `d`, `c ∈ N(d)` and `d ∈ N(c)`, and for `e ∈ {c, d}`,
   `1 / |N(e)| > 0` and
   `log λ^L_e = (ε^L_c + ε^L_d + ∑_{q ∈ N(e) ∖ {c, d}} ε^L_q) / |N(e)|`.

`Fin K` relabels ages `1, …, K`. No distribution for the hyperparameters or sociability is
specified: the law is conditional on their fixed values.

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
