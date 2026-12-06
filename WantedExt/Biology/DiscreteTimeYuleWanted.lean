/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.DiscreteTimeYuleWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- Living cells, represented by their lineage depth and mutational burden. List positions
identify distinct cells even when their depths and burdens agree. The progenitor has both
counts zero. At division `i`, the selected mother is removed and two daughters are appended;
each inherits her burden and adds its own new mutations. Infinite sites makes this addition
exact: new mutations are distinct from all previous mutations and from one another. -/
def population {Ω : Type*} (select : (i : ℕ) → Ω → Fin (i + 1))
    (mutations : ℕ → Fin 2 → Ω → ℕ) : ℕ → Ω → List (ℕ × ℕ)
  | 0, _ => [(0, 0)]
  | i + 1, ω =>
      let cells := population select mutations i ω
      let j := (select i ω).val
      let mother := cells.getD j (0, 0)
      cells.eraseIdx j ++
        [(mother.1 + 1, mother.2 + mutations i 0 ω),
         (mother.1 + 1, mother.2 + mutations i 1 ω)]

/-- Number of living cells of lineage depth `ℓ` after `i` divisions. -/
def divisionCount {Ω : Type*} (select : (i : ℕ) → Ω → Fin (i + 1))
    (mutations : ℕ → Fin 2 → Ω → ℕ) (ℓ i : ℕ) (ω : Ω) : ℕ :=
  (population select mutations i ω).countP (fun cell => cell.1 == ℓ)

/-- Number of living cells carrying exactly `k` mutations after `i` divisions. -/
def burdenCount {Ω : Type*} (select : (i : ℕ) → Ω → Fin (i + 1))
    (mutations : ℕ → Fin 2 → Ω → ℕ) (k i : ℕ) (ω : Ω) : ℕ :=
  (population select mutations i ω).countP (fun cell => cell.2 == k)

/-- Uniform selection at every step and Poisson acquisitions for each daughter, with joint
independence of all selections and acquisitions. `HasLaw` includes a.e. measurability.
Independence includes fresh selections from the entire past; shared inherited mutations do
not make the burdens of different living cells independent. -/
def IsYuleNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ≥0)
    (select : (i : ℕ) → Ω → Fin (i + 1)) (mutations : ℕ → Fin 2 → Ω → ℕ) : Prop :=
  (∀ i, HasLaw (select i)
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin (i + 1)))) P) ∧
  (∀ i d, HasLaw (mutations i d) (poissonMeasure μ) P) ∧
  iIndepFun (β := fun j : ℕ ⊕ (ℕ × Fin 2) =>
      match j with
      | .inl i => Fin (i + 1)
      | .inr _ => ℕ)
    (m := fun j => match j with
      | .inl _ => inferInstance
      | .inr _ => inferInstance)
    (fun j => match j with
      | .inl i => select i
      | .inr (i, d) => mutations i d) P

/-- Expected division and mutational-burden distributions of the discrete-time Yule process.
Starting with one mutation-free progenitor, a uniformly chosen living cell divides into two
at each step. Both daughters inherit the mother's mutations and independently acquire
Poisson(`μ`) new, distinct mutations, independently of all selections and other acquisitions.
Depth is the number of divisions on a root-to-cell lineage; `μ ≥ 0` is encoded by `ℝ≥0`.

After `i ≥ 1` divisions, the population has `i + 1` cells. Its expected depth-`ℓ` count is
`Nat.stirlingFirst i ℓ * 2^ℓ / i!` for `1 ≤ ℓ ≤ i`. Its expected burden-`k` count is the
sum of these coefficients times the Poisson(`ℓ * μ`) mass at `k`, including `k = 0` and
`μ = 0`. Equivalently, replace each expected division class by that Poisson mass function.
For fixed `i`, this expected burden distribution is the same for any realization of the
model with the same `μ`. These are expected cell counts, whose total is `i + 1`.
The division-class recurrence is solved by the unsigned Stirling recurrence; conditioning
on lineage depth converts a sum of independent Poisson acquisitions to Poisson(`ℓ * μ`).

Source: C. Morison, D. Stark and W. Huang, "Single-cell mutational burden distributions in
birth–death processes", PLOS Computational Biology 21 (2025), e1013241, Results (division
and mutational burden distributions), https://doi.org/10.1371/journal.pcbi.1013241.
Preprint: arXiv:2309.06355, https://doi.org/10.48550/arXiv.2309.06355. -/
public theorem_wanted expected_division_and_burden_counts
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℝ≥0) (select : (i : ℕ) → Ω → Fin (i + 1))
    (mutations : ℕ → Fin 2 → Ω → ℕ)
    (hnoise : IsYuleNoise P μ select mutations) (i : ℕ) (hi : 1 ≤ i) :
    (∀ ω, (population select mutations i ω).length = i + 1) ∧
    (∀ ℓ, Integrable (fun ω => (divisionCount select mutations ℓ i ω : ℝ)) P) ∧
    (∀ k, Integrable (fun ω => (burdenCount select mutations k i ω : ℝ)) P) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ i →
      (∫ ω, (divisionCount select mutations ℓ i ω : ℝ) ∂P) =
        (Nat.stirlingFirst i ℓ : ℝ) * 2 ^ ℓ / (i.factorial : ℝ)) ∧
    (∀ k : ℕ,
      (∫ ω, (burdenCount select mutations k i ω : ℝ) ∂P) =
        ∑ ℓ ∈ Finset.range (i + 1),
          ((Nat.stirlingFirst i ℓ : ℝ) * 2 ^ ℓ / (i.factorial : ℝ)) *
            (Real.exp (-((ℓ : ℝ) * (μ : ℝ))) * ((ℓ : ℝ) * (μ : ℝ)) ^ k /
              (k.factorial : ℝ))) ∧
    (∀ k : ℕ,
      (∫ ω, (burdenCount select mutations k i ω : ℝ) ∂P) =
        ∑ ℓ ∈ Finset.range (i + 1),
          (∫ ω, (divisionCount select mutations ℓ i ω : ℝ) ∂P) *
            (poissonMeasure ((ℓ : ℝ≥0) * μ)).real {k}) ∧
    (∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
      (select' : (j : ℕ) → Θ → Fin (j + 1)) (mutations' : ℕ → Fin 2 → Θ → ℕ),
      IsYuleNoise Q μ select' mutations' → ∀ k : ℕ,
        (∫ ω, (burdenCount select mutations k i ω : ℝ) ∂P) =
          ∫ θ, (burdenCount select' mutations' k i θ : ℝ) ∂Q)

end WantedExt.Biology.DiscreteTimeYuleWanted
