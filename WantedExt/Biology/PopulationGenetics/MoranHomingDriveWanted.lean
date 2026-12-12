/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MoranHomingDrive
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.Defs

/-!
# Fixation in the Moran model of a homing drive with resistance

The page's statements for the chain of
`Domains.Biology.PopulationGenetics.MoranHomingDrive`: started from drive and wild-type
homozygotes, the chain reaches a state in which one allele is fixed, and once the drive
allele is absent it stays absent, so the drive is lost whenever a conversion fails and no
drive copies remain.

## References

* C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, "Current CRISPR gene drive
  systems are likely to be highly invasive in wild populations", *eLife* 7 (2018), e33423,
  <https://doi.org/10.7554/eLife.33423>, Materials and methods, "Well-mixed finite population
  model", equations (1)–(2).
-/

open MeasureTheory Set

open Domains.Biology.PopulationGenetics.MoranHomingDrive

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.MoranHomingDriveWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A trajectory of the chain**: at each step the state moves according to the one-step
law, so a transition with probability zero never occurs.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, the three events of a step. -/
def IsTrajectory {N : ℕ} (P : ℝ) (f : Genotype → ℝ) (c : ℕ → Counts N) : Prop :=
  ∀ t, ∃ γ δ : Genotype, 0 < stepProb P f (c t) γ δ ∧
    (c (t + 1)).count = Function.update
      (Function.update (c t).count δ ((c t).count δ - 1))
      γ ((c t).count γ + 1)

/-- **An allele that is absent stays absent.** No step can create a copy of an allele that no
individual carries, because every gamete comes from a parent and the transmission
probabilities of an absent allele vanish — for the drive allele this is why a population
without drive copies never regains them.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, equations (1)–(2). -/
theorem_wanted alleleCount_eq_zero_of_eq_zero {N : ℕ} {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1)
    {f : Genotype → ℝ} (hf : ∀ α, 0 < f α) {c : ℕ → Counts N} (hc : IsTrajectory P f c)
    {A : Allele} {t : ℕ} (hzero : alleleCount (c t) A = 0) :
    ∀ s, t ≤ s → alleleCount (c s) A = 0

/-- **Fixation.** Started from `i` drive homozygotes and `N - i` wild-type homozygotes, the
chain reaches, almost surely, a state in which one allele is fixed: the drive is lost and the
wild type or the resistant allele fills the population, or the drive itself fixes.

Source: C. Noble, B. Adlam, G. M. Church, K. M. Esvelt and M. A. Nowak, *eLife* 7 (2018),
e33423, Materials and methods, "Well-mixed finite population model". -/
theorem_wanted exists_fixation {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1)
    {f : Genotype → ℝ} (hf : ∀ α, 0 < f α) (i : ℕ) (hi : i ≤ N)
    [MeasurableSpace (Counts N)] (prob : Measure (ℕ → Counts N))
    [IsProbabilityMeasure prob]
    (hchain : ∀ᵐ c ∂prob, IsTrajectory P f c)
    (hstart : ∀ᵐ c ∂prob, (c 0).count Genotype.DD = i ∧ (c 0).count Genotype.WW = N - i ∧
      ∀ γ, γ ≠ Genotype.DD → γ ≠ Genotype.WW → (c 0).count γ = 0) :
    ∀ᵐ c ∂prob, ∃ t : ℕ, ∃ A : Allele, IsFixed (c t) A

end WantedExt.Biology.PopulationGenetics.MoranHomingDriveWanted
