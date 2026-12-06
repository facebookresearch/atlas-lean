/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import MathlibExt.Probability.Statistics.BernoulliMLE

@[expose] public section

namespace WantedExt.Biology.CollapsedHaplotypeMLEWanted

open MathlibExt.Probability.Statistics.BernoulliMLE

abbrev Haplotype (L : ℕ) := Fin L → Bool

/-- The joint law of `K` independent haplotypes with population law `f`. -/
noncomputable def independentDraws {L : ℕ} (f : PMF (Haplotype L)) (K : ℕ) :
    PMF (Fin K → Haplotype L) :=
  PMF.ofFintype (fun ys => ∏ j, f (ys j)) (by
    rw [← Fintype.prod_sum]
    have hf : (∑ y, f y) = 1 := by
      simpa only [tsum_fintype] using f.tsum_coe
    simp only [hf, Finset.prod_const_one])

def poolTotals {L : ℕ} (k : ℕ) (ys : Fin (2 * k) → Haplotype L) (l : Fin L) : ℕ :=
  ∑ j, if ys j l = true then 1 else 0

def collapsed {L : ℕ} (k : ℕ) (ys : Fin (2 * k) → Haplotype L) : Haplotype L :=
  fun l => decide (1 ≤ poolTotals k ys l)

noncomputable def collapsedLaw {L : ℕ} (k : ℕ) (f : PMF (Haplotype L)) :
    PMF (Haplotype L) :=
  (independentDraws f (2 * k)).map (collapsed k)

def zeroOn {L : ℕ} (y : Haplotype L) (Λ : Finset (Fin L)) : Prop :=
  ∀ l ∈ Λ, y l = false

noncomputable def zeroMoment {L : ℕ} (f : Haplotype L → ℝ)
    (Λ : Finset (Fin L)) : ℝ := by
  classical
  exact ∑ y, if zeroOn y Λ then f y else 0

noncomputable def zeroMass {L : ℕ} (f : PMF (Haplotype L))
    (Λ : Finset (Fin L)) : ℝ :=
  zeroMoment (fun y => (f y).toReal) Λ

noncomputable def zeroSample {L n : ℕ} (z : Fin n → Haplotype L)
    (Λ : Finset (Fin L)) : Fin n → Bool := by
  classical
  exact fun i => decide (zeroOn (z i) Λ)

noncomputable def zeroCount {L n : ℕ} (z : Fin n → Haplotype L)
    (Λ : Finset (Fin L)) : ℕ :=
  (Finset.univ.filter (fun i => zeroSample z Λ i = true)).card

def zeroLoci {L : ℕ} (y : Haplotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun l => y l = false)

def oneLoci {L : ℕ} (y : Haplotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun l => y l = true)

/-- **Collapsed-data haplotype reconstruction.** A pool of `k` diploid individuals
contains `K = 2 * k` independent haplotypes. Its zero-locus probabilities are the
`K`th powers of the population zero-locus probabilities. For `n > 0`, each empirical
zero-locus proportion is a Bernoulli maximum-likelihood estimate. The empirical
collapsed law maximizes the unrestricted multinomial likelihood, and inversion
of its zero-locus probabilities gives the stated inclusion-exclusion estimator.

The reconstruction is characterized by all of its zero-locus marginals, rather
than defined by the displayed formula. It is real-valued: empirical inversion can
give negative coordinates, so the source's closed-form collapsed-data estimator
does not in general maximize likelihood over the haplotype probability simplex.
The positivity of `n` and `k` supplies the source's nonempty sample and pool.

Source: A. Y. Kuk, X. Li, J. Xu and J. Xu, "An EM algorithm based on an internal list
for estimating haplotype distributions of rare variants from pooled genotype data",
*BMC Genetics* 14:82 (2013), Methods, Eq. 1,
https://doi.org/10.1186/1471-2156-14-82, PMCID: PMC3847674. -/
public theorem_wanted collapsedHaplotypeMLE_spec (L n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) (f : PMF (Haplotype L))
    (z : Fin n → Haplotype L) :
    (∀ Λ : Finset (Fin L),
      zeroMass (collapsedLaw k f) Λ = zeroMass f Λ ^ (2 * k)) ∧
    (∀ Λ : Finset (Fin L),
      sampleProportion (zeroSample z Λ) = (zeroCount z Λ : ℝ) / n ∧
      IsMaxOn (bernoulliLikelihood (zeroSample z Λ)) (Set.Icc (0 : ℝ) 1)
        (sampleProportion (zeroSample z Λ))) ∧
    ∃ ĝ : PMF (Haplotype L),
      IsMaxOn (fun g : PMF (Haplotype L) => ∏ i, g (z i)) Set.univ ĝ ∧
      (∀ Λ : Finset (Fin L), zeroMass ĝ Λ = (zeroCount z Λ : ℝ) / n) ∧
      ∃ fhat : Haplotype L → ℝ,
        (∀ Λ : Finset (Fin L),
          zeroMoment fhat Λ = Real.rpow (zeroMass ĝ Λ) (1 / (2 * k : ℝ))) ∧
        (∀ y : Haplotype L,
          fhat y = Real.rpow ((zeroCount z (zeroLoci y) : ℝ) / n)
              (1 / (2 * k : ℝ)) +
            ∑ r ∈ Finset.Icc 1 (oneLoci y).card,
              (-1 : ℝ) ^ r * ∑ S ∈ (oneLoci y).powersetCard r,
                Real.rpow ((zeroCount z (zeroLoci y ∪ S) : ℝ) / n)
                  (1 / (2 * k : ℝ)))

end WantedExt.Biology.CollapsedHaplotypeMLEWanted
