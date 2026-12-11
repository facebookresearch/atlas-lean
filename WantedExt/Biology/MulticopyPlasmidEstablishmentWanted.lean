/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Finset.Powerset
public import Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations

@[expose] public section

namespace WantedExt.Biology.MulticopyPlasmidEstablishmentWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

/-- The marginal hypergeometric probability for one daughter. -/
noncomputable def segregationProb (n i k : ℕ) : ℝ :=
  ((2 * i).choose k : ℝ) * ((2 * n - 2 * i).choose (n - k) : ℝ) /
    ((2 * n).choose n : ℝ)

/-- One representative per unordered daughter pair: the smaller mutant count `k ≤ i`. -/
def pairRepresentatives (n i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).filter fun k => 2 * i - k ≤ n

/-- The probability of the unordered daughter pair represented by `k ≤ i`. -/
noncomputable def pairProb (n i k : ℕ) : ℝ :=
  if k = i then segregationProb n i k else 2 * segregationProb n i k

/-- The waiting time and mutant offspring of one cell. Positive-rate lifetimes are
exponential and independent of the event outcome; a zero-rate cell has infinite lifetime. -/
noncomputable def cellEventLaw (n : ℕ) (birth death : ℕ → ℝ) (i : ℕ) :
    Measure (ℝ≥0∞ × Population) :=
  if birth i + death i = 0 then Measure.dirac (⊤, [i])
  else (Measure.map ENNReal.ofReal (expMeasure (birth i + death i))).prod
    (offspringLaw n birth death i)

/-- Eventual extinction from a type-`i` founder: the supremum of empty-generation probabilities. -/
noncomputable def extinctionProb (n : ℕ) (birth death : ℕ → ℝ) (i : ℕ) : ℝ :=
  (⨆ g : ℕ, generationLaw n birth death g [i] {[]}).toReal

/-- Extend a vector on types `0,…,n` by `1` outside that range. Only supported daughter
counts are used in the extinction equations. -/
def extendVector (n : ℕ) (q : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : i ≤ n then q ⟨i, Nat.lt_succ_of_le h⟩ else 1

/-- The unit-cube solutions of the extinction equations, with one summand per unordered
pair and the extinct wild-type boundary value `q₀ = 1`. -/
def extinctionSolutions (n : ℕ) (birth death : ℕ → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {q | q 0 = 1 ∧ (∀ i, q i ∈ Icc 0 1) ∧
    ∀ i : Fin (n + 1), 0 < i.val →
      (birth i.val + death i.val) * q i = death i.val + birth i.val *
        ∑ k ∈ pairRepresentatives n i.val,
          pairProb n i.val k * extendVector n q k * extendVector n q (2 * i.val - k)}

/-- **Establishment under random plasmid segregation.** With `n ≥ 1`, nonnegative cell
rates, no new mutation or plasmid transmission, and subcritical wild type, uniform segregation
has the hypergeometric marginal and the stated unordered-pair probabilities. Rare mutant
families have independent multitype branching laws on types `1,…,n`, exponential cell clocks,
and division/death rates `birth i`/`death i`. Their extinction vector is the componentwise least
unit-cube solution of the backward equations with `q₀ = 1`. Establishment from one mutant
copy is `1 - q₁`, with the one-copy supercritical and two-copy square-root formulas below.
The positive division rates in the two-copy refinement make the source's ratios `r` and `r₂`
well-defined; no positivity assumption is imposed on division rates in the general model.
Wild-type branches are pruned from the mutant genealogy because they cannot produce mutants.
The single-type limits use the imported linear birth–death extinction probability.

Source: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, Equation 1, Equations 4–5 and Appendix A,
https://doi.org/10.1534/genetics.119.303012. -/
theorem_wanted establishment_random_segregation (n : ℕ) (birth death : ℕ → ℝ)
    (hn : 1 ≤ n) (hbirth : ∀ i ≤ n, 0 ≤ birth i) (hdeath : ∀ i ≤ n, 0 ≤ death i)
    (hwild : birth 0 < death 0) :
    (∀ i ≤ n, ∀ k ≤ n,
      (daughterLaw n i {(k, 2 * i - k)}).toReal = segregationProb n i k) ∧
    (∀ i ≤ n, ∀ k ∈ pairRepresentatives n i,
      (daughterLaw n i {p | p = (k, 2 * i - k) ∨ p = (2 * i - k, k)}).toReal =
        pairProb n i k) ∧
    (∀ i, 0 < i → i ≤ n →
      IsProbabilityMeasure (cellEventLaw n birth death i) ∧
      (∀ t : ℝ, 0 ≤ t →
        cellEventLaw n birth death i (Ioi (ENNReal.ofReal t) ×ˢ univ) =
          ENNReal.ofReal (Real.exp (-(birth i + death i) * t))) ∧
      (birth i + death i) * (cellEventLaw n birth death i (univ ×ˢ {[]})).toReal = death i ∧
      (birth i + death i) *
        (cellEventLaw n birth death i (univ ×ˢ {cells | cells ≠ []})).toReal = birth i) ∧
    (∀ g : ℕ, ∀ founders : Population, (∀ i ∈ founders, i ≤ n) →
      IsProbabilityMeasure (generationLaw n birth death g founders) ∧
      generationLaw n birth death g founders {cells | ∀ i ∈ cells, 0 < i ∧ i ≤ n} = 1) ∧
    (∀ g : ℕ, ∀ left right : Population,
      (∀ i ∈ left, i ≤ n) → (∀ i ∈ right, i ≤ n) →
      generationLaw n birth death g (left ++ right) =
        Measure.map (fun p : Population × Population => p.1 ++ p.2)
          ((generationLaw n birth death g left).prod (generationLaw n birth death g right))) ∧
    Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 0) (death 0))
      atTop (𝓝 1) ∧
    IsLeast (extinctionSolutions n birth death)
      (fun i : Fin (n + 1) => extinctionProb n birth death i.val) ∧
    establishmentProb n birth death = 1 - extinctionProb n birth death 1 ∧
    (n = 1 → death 1 < birth 1 →
      Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 1) (death 1))
        atTop (𝓝 (extinctionProb n birth death 1)) ∧
      establishmentProb n birth death = 1 - death 1 / birth 1) ∧
    (n = 2 → 0 < birth 1 → 0 < birth 2 → death 2 / birth 2 < 1 →
      establishmentProb n birth death =
        1 / 4 - 3 / 4 * (death 1 / birth 1) +
          1 / 4 * Real.sqrt (9 - 6 * (death 1 / birth 1) + 9 * (death 1 / birth 1) ^ 2 -
            8 * (death 2 / birth 2)))

end WantedExt.Biology.MulticopyPlasmidEstablishmentWanted
