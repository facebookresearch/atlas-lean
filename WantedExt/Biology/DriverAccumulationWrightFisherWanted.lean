/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open scoped ENNReal BigOperators

/-- The class counts of independently sampled offspring: for a class `a r ∈ {0, …, k}` of each
of `m` offspring, the vector whose `j`-th entry is the number of offspring of class `j`. -/
def histogram (k m : ℕ) (a : Fin m → Fin (k + 1)) : Fin (k + 1) → ℕ :=
  fun j => (univ.filter fun r => a r = j).card

/-- The number of mutated driver genes of a binary genotype `g : Fin d → Bool`: the number of
genes `a` with `g a = true`. -/
def driverCount (d : ℕ) (g : Fin d → Bool) : ℕ :=
  (univ.filter fun a => g a = true).card

/-- The error class of a binary genotype: its number of mutated drivers when that is below `k`,
and `k` otherwise, that is, `min k (driverCount d g)`. -/
def errorClass (d k : ℕ) (g : Fin d → Bool) : Fin (k + 1) :=
  ⟨min k (driverCount d g), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- The `k + 1` class counts of a population of `n` binary genotypes `z a`: the histogram of
their error classes. -/
def genotypeClassCounts (d k n : ℕ) (z : Fin n → Fin d → Bool) : Fin (k + 1) → ℕ :=
  histogram k n (fun a => errorClass d k (z a))

/-- The law of one offspring of a population of `n` binary genotypes `z a` under the parameters
`P`: a parent `a` is chosen with probability `(1 + s)^{c_a} / ∑_b (1 + s)^{c_b}`, where `c_a` is
the number of mutated drivers of `z a`, and each of its genes is then mutated independently with
probability `u`, with no back mutation (the child's gene is `z a gene || η gene` for independent
Bernoulli(`u`) draws `η gene`). -/
noncomputable def genotypeOffspringLaw (P : Params) (n : ℕ) (z : Fin n → Fin P.d → Bool) :
    Measure (Fin P.d → Bool) :=
  ∑ a : Fin n, ENNReal.ofReal
    ((1 + P.s) ^ driverCount P.d (z a) / ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) •
      Measure.map (fun η : Fin P.d → Bool => fun gene => z a gene || η gene)
        (Measure.pi fun _ : Fin P.d =>
          bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))

/-- **Transition of the driver-accumulation Wright–Fisher path law at every generation.** For
population sizes `N`, an initial state `m₀`, a generation `t`, a set `A` of histories of the
generations `0, …, t` and a state `b`, the probability under `pathLaw P N m₀` that the history
lies in `A` and generation `t + 1` equals `b` is the integral over the event that the history
lies in `A` of `nextGenLaw P (N (t + 1)) (ω t) b`, the probability that the next generation of
`N (t + 1)` cells is `b` given generation `t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
theorem_wanted pathLaw_transition (P : Params) (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) (t : ℕ)
    (A : Set (Fin (t + 1) → Fin (P.k + 1) → ℕ)) (b : Fin (P.k + 1) → ℕ) :
    pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
      ∫⁻ ω in {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A},
        nextGenLaw P (N (t + 1)) (ω t) b ∂pathLaw P N m₀

/-- **Reduction of the binary-genotype model to error classes.** Let `n > 0` binary genotypes
`z a` each have fewer than `k` mutated drivers. Then the class counts of `m > 0` independent
offspring, each drawn from `genotypeOffspringLaw P n z`, have the law of the next generation of
`m` cells of the error-class model, `nextGenLaw P m` of the class counts of `z`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
theorem_wanted genotypeClassCounts_offspring (P : Params) (n m : ℕ)
    (z : Fin n → Fin P.d → Bool) (hn : 0 < n) (hm : 0 < m)
    (hz : ∀ a, driverCount P.d (z a) < P.k) :
    Measure.map (genotypeClassCounts P.d P.k m)
        (Measure.pi fun _ : Fin m => genotypeOffspringLaw P n z) =
      (nextGenLaw P m (genotypeClassCounts P.d P.k n z)).toMeasure

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
