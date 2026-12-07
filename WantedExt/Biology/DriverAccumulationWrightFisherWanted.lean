/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

/-- Class counts, with the last coordinate collecting all cells at the cancer threshold. -/
abbrev ClassCounts (k : ℕ) := Fin (k + 1) → ℕ

/-- Counts divided by the positive population size in the model. -/
noncomputable def frequencies (k N : ℕ) (n : ClassCounts k) : Fin (k + 1) → ℝ :=
  fun j => (n j : ℝ) / N

/-- Each driver multiplies fitness by `1 + s`, with normalization by mean fitness. -/
noncomputable def relativeFitness (k : ℕ) (s : ℝ) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : ℝ :=
  (1 + s) ^ j.val / ∑ l, (1 + s) ^ l.val * x l

/-- Forward mutation from parent class `i`: exact counts below `k`, and a binomial
upper tail at `k`. Natural subtractions in the exact-count branch satisfy `i ≤ j < k ≤ d`.
For a threshold-class parent the upper-tail threshold is zero. -/
noncomputable def mutationProbability (d k : ℕ) (u : unitInterval)
    (i j : Fin (k + 1)) : ℝ :=
  if j.val < k then
    if i.val ≤ j.val then
      ((d - i.val).choose (j.val - i.val) : ℝ) *
        (u : ℝ) ^ (j.val - i.val) * (1 - (u : ℝ)) ^ (d - j.val)
    else 0
  else (binomial (d - i.val) u).real {r | k - i.val ≤ r}

/-- Choose a parent proportionally to fitness, then mutate its unmutated drivers. -/
noncomputable def offspringProbabilities (d k : ℕ) (u : unitInterval) (s : ℝ)
    (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  ∑ i, relativeFitness k s x i * x i * mutationProbability d k u i j

/-- Histogram of the classes of independently sampled offspring. -/
def histogram (k m : ℕ) (a : Fin m → Fin (k + 1)) : ClassCounts k :=
  fun j => (univ.filter fun r => a r = j).card

/-- The joint multinomial law: the histogram of `m` independent class draws.
It is a probability measure when `q` is nonnegative and sums to one. -/
noncomputable def classCountLaw (k m : ℕ) (q : Fin (k + 1) → ℝ) :
    Measure (ClassCounts k) :=
  Measure.map (histogram k m) (Measure.pi fun _ : Fin m =>
    ∑ j : Fin (k + 1), ENNReal.ofReal (q j) • Measure.dirac j)

/-- A binary genotype's actual number of mutated drivers. -/
def driverCount (d : ℕ) (g : Fin d → Bool) : ℕ :=
  (univ.filter fun a => g a = true).card

/-- Exact driver counts below the threshold, with all higher counts in class `k`. -/
def errorClass (d k : ℕ) (g : Fin d → Bool) : Fin (k + 1) :=
  ⟨min k (driverCount d g), by omega⟩

/-- The `k + 1` class counts of a population of binary genotypes. -/
def genotypeClassCounts (d k n : ℕ) (z : Fin n → Fin d → Bool) : ClassCounts k :=
  histogram k n (fun a => errorClass d k (z a))

/-- One offspring in the full genotype model: fitness-proportional parental sampling
and independent Bernoulli mutations at each gene. Boolean disjunction excludes back mutation. -/
noncomputable def genotypeOffspringLaw (d n : ℕ) (u : unitInterval) (s : ℝ)
    (z : Fin n → Fin d → Bool) : Measure (Fin d → Bool) :=
  ∑ a : Fin n, ENNReal.ofReal
    ((1 + s) ^ driverCount d (z a) / ∑ b : Fin n, (1 + s) ^ driverCount d (z b)) •
      Measure.map (fun η : Fin d → Bool => fun gene => z a gene || η gene)
        (Measure.pi fun _ : Fin d => bernoulliMeasure true false u)

/-- First generation containing a threshold-class cell; infinity if no such generation exists. -/
noncomputable def waitingTime (k : ℕ) (X : ℕ → ClassCounts k) : WithTop ℕ :=
  hittingAfter (fun t (_ : Unit) => X t) {n | 0 < n (Fin.last k)} 0 ()

/-- A population-path law with deterministic positive sizes and the specified initial counts.
The integral identity gives the joint multinomial transition conditional on every event in
the complete history through generation `t`, including histories of zero probability. -/
def IsDriverAccumulationLaw (d k : ℕ) (u : unitInterval) (s : ℝ) (N : ℕ → ℕ)
    (initial : ClassCounts k) (μ : Measure (ℕ → ClassCounts k)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ X ∂μ, X 0 = initial ∧ ∀ t, ∑ j, X t j = N t) ∧
  (∀ (t : ℕ) (A : Set (Fin (t + 1) → ClassCounts k)) (b : ClassCounts k),
    μ {X | (fun r : Fin (t + 1) => X r.val) ∈ A ∧ X (t + 1) = b} =
      ∫⁻ X in {X | (fun r : Fin (t + 1) => X r.val) ∈ A},
        classCountLaw k (N (t + 1))
          (offspringProbabilities d k u s (frequencies k (N t) (X t))) {b} ∂μ)

/-- **Driver-accumulation Wright–Fisher model.** For `1 ≤ k ≤ d`, mutation probability
`0 < u < 1` per gene per division, and driver advantage `s ≥ 0`, construct a population-path
probability law with `k + 1` error classes, fitness `(1+s)^j` divided by mean fitness,
forward binomial mutation, and conditionally independent offspring giving the joint multinomial
next-generation counts. The requested certificates include normalized parental and offspring
probabilities, the multinomial mass formula, and reduction of the full `2^d` binary-genotype
model to error classes before the first threshold-class cell appears. The waiting time is that
first generation, with infinity for a path that never reaches the threshold.

Positive population sizes are required for frequencies. `N` is a prescribed integer size
schedule: the source's approximate exponential growth and numerical examples do not specify
an exact integer recursion. Initial counts may be any counts summing to `N 0`.
The zero-mutation, zero-selection, one-driver specialization reuses the neutral transition
matrix `MathlibExt.Biology.PopulationGenetics.WrightFisherChain.wrightFisher`.

Source: N. Beerenwinkel et al., "Genetic progression and the waiting time to cancer",
PLoS Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
def_wanted driverAccumulationWrightFisher (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (s : ℝ) (hs : 0 ≤ s) (N : ℕ → ℕ) (hN : ∀ t, 0 < N t)
    (initial : ClassCounts k) (hinitial : ∑ j, initial j = N 0) :
    {μ : Measure (ℕ → ClassCounts k) //
      IsDriverAccumulationLaw d k u s N initial μ ∧
      (∀ (t : ℕ) (n : ClassCounts k), (∑ j, n j) = N t →
        let x := frequencies k (N t) n
        let θ := offspringProbabilities d k u s x
        (∑ i, relativeFitness k s x i * x i) = 1 ∧
        (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j) = 1 ∧
        mutationProbability d k u (Fin.last k) (Fin.last k) = 1 ∧
        IsProbabilityMeasure (classCountLaw k (N (t + 1)) θ) ∧
        (∀ b : ClassCounts k,
          classCountLaw k (N (t + 1)) θ {b} = ENNReal.ofReal
            (if (∑ j, b j) = N (t + 1) then
              (Nat.multinomial univ b : ℝ) * ∏ j, θ j ^ b j else 0))) ∧
      (∀ (n m : ℕ) (z : Fin n → Fin d → Bool), 0 < n → 0 < m →
        (∀ a, driverCount d (z a) < k) →
        Measure.map (genotypeClassCounts d k m)
          (Measure.pi fun _ : Fin m => genotypeOffspringLaw d n u s z) =
        classCountLaw k m (offspringProbabilities d k u s
          (frequencies k n (genotypeClassCounts d k n z)))) ∧
      (∀ (X : ℕ → ClassCounts k) (t : ℕ),
        (waitingTime k X ≤ (t : WithTop ℕ) ↔ ∃ r ≤ t, 0 < X r (Fin.last k)) ∧
        (waitingTime k X = ⊤ ↔ ∀ r, X r (Fin.last k) = 0)) ∧
      (∀ (M : ℕ), 0 < M → ∀ i j : Fin (M + 1),
        classCountLaw 1 M (offspringProbabilities 1 1 0 0
          (frequencies 1 M (fun a => if a = 0 then M - i.val else i.val)))
          {fun a => if a = 0 then M - j.val else j.val} =
        ENNReal.ofReal
          ((MathlibExt.Biology.PopulationGenetics.WrightFisherChain.wrightFisher M).prob i j))}

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
