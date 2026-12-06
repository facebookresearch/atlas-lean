/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.MonteCarloPermutationPValue
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Extr

/-! # Beta approximation of cis-QTL permutation p-values -/

@[expose] public section

namespace WantedExt.Biology.CisQTLBetaApproximationWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting

/-- Minimum of a nonempty family of nominal p-values. -/
noncomputable def minimumPValue {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ p

/-- The smallest, over the `L` variants, of the nominal p-value of the phenotype with its samples
permuted by `σ` against variant `i`'s unpermuted dosages, for a supplied nominal test; the identity
permutation gives the observed minimum. Ongen et al. (2016, Section 2.2) use the Pearson-correlation
test. -/
noncomputable def scanMinimum {N L : ℕ} (hL : 0 < L)
    (nominal : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (G : Fin L → Fin N → ℝ) (P : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  minimumPValue hL (fun i => nominal (P ∘ σ) (G i))

/-- Count permutation minima at most the observed minimum in the first `R` draws. -/
noncomputable def extremeCount (p : ℕ → ℝ) (pn : ℝ) (R : ℕ) : ℕ :=
  numBelow (fun j : Fin R => p j) pn

/-- First prefix attaining `B` extreme minima, or the budget `M`, including zero budgets. -/
noncomputable def adaptiveStop (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℕ :=
  Nat.find (show ∃ t, B ≤ extremeCount p pn t ∨ t = M from ⟨M, Or.inr rfl⟩)

/-- The adaptive adjustment `(min(r_t, B) + 1) / (min(t, M) + 1)` on the prefix actually sampled,
where `t` is the adaptive stop and `r_t` is the number of the first `t` permutation minima that are
at most the observed minimum. -/
noncomputable def adaptivePValue (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℝ :=
  let t := adaptiveStop p pn B M
  ((min (extremeCount p pn t) B : ℕ) + 1 : ℝ) / ((min t M : ℕ) + 1 : ℝ)

/-- Beta log-likelihood of the permutation minima; its statistical domain has positive
shape parameters and all observations strictly between zero and one. -/
noncomputable def betaLogLikelihood {R : ℕ} (p : Fin R → ℝ) (θ : ℝ × ℝ) : ℝ :=
  (θ.1 - 1) * ∑ j, Real.log (p j) +
    (θ.2 - 1) * ∑ j, Real.log (1 - p j) - (R : ℝ) * Real.log (beta θ.1 θ.2)

/-- Lower-tail adjusted value at the observed minimum, for the supplied beta shapes. -/
noncomputable def betaAdjustedPValue (θ : ℝ × ℝ) (pn : ℝ) : ℝ :=
  (betaMeasure θ.1 θ.2).real (Set.Iic pn)

/-- Cis-QTL permutation adjustment and the beta approximation of permutation minima. Phenotype-only
permutations preserve the fixed genotypes and hence their LD. Ties are extreme (Ongen et al.,
Sections 2.3–2.4, count only null correlations stronger than the observed one); negating the minimum
matches the prerequisite statistic's upper-tail convention. The direct adjustment has the Monte
Carlo floor, and the adaptive adjustment uses the first prefix reaching its extreme-outcome
threshold or permutation budget.

For a nonempty jointly independent family of uniform nominal p-values, the minimum has law
`Beta(1, L)` and CDF `1 - (1 - p)^L` on `[0, 1]`. At the supplied fitted pair (positive shapes, a
global maximiser) and interior observations, the displayed beta log-likelihood equals the sum of log
densities. A fitted pair is supplied together with positivity and global maximality, so existence of
an MLE is not asserted. Its reported adjustment is the lower tail, which can be arbitrarily far
below the Monte Carlo floor. Calibration is exact under the additional hypothesis that the minimum
has that beta law.

Ongen et al. (Section 3) read the fitted second shape as an effective test count; a first shape near
one, a smaller effective count under LD, and calibration with hundreds to a thousand permutations
are empirical descriptions, without universal parameter bounds or a guarantee for an estimated law.
Per-phenotype adjusted values may be supplied to a genome-wide FDR procedure such as
Storey–Tibshirani; no FDR guarantee is inferred from the fitting step alone.

Source: H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands
of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December
2015), Sections 2.2–2.6 (Equations 1–5) and 3, https://doi.org/10.1093/bioinformatics/btv722. -/
public theorem_wanted cisQTL_permutation_beta_adjustment
    (N L R B M : ℕ) (hL : 0 < L)
    (nominal : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hnominal : ∀ P g, nominal P g ∈ Set.Icc (0 : ℝ) 1)
    (G : Fin L → Fin N → ℝ) (P : Fin N → ℝ)
    (g : ℕ → Equiv.Perm (Fin N)) :
    let pn := scanMinimum hL nominal G P 1
    let p := fun j => scanMinimum hL nominal G P (g j)
    let r := extremeCount p pn R
    let t := adaptiveStop p pn B M
    let pd := monteCarloPermutationPValue
      (fun σ => -scanMinimum hL nominal G P σ) (1 : Equiv.Perm (Fin N))
      (fun j : Fin R => g j)
    (pn ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧
    (pd = ((r : ℝ) + 1) / ((R : ℝ) + 1) ∧ 1 / ((R : ℝ) + 1) ≤ pd) ∧
    (t ≤ M ∧ extremeCount p pn t ≤ B ∧
      (t = M ∨ extremeCount p pn t = B) ∧
      (∀ s < t, s < M ∧ extremeCount p pn s < B) ∧
      adaptivePValue p pn B M =
        ((extremeCount p pn t : ℝ) + 1) / ((t : ℝ) + 1)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin L → Ω → ℝ),
      iIndepFun X μ →
      (∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) →
      HasLaw (fun ω => minimumPValue hL (fun i => X i ω)) (betaMeasure 1 (L : ℝ)) μ ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | minimumPValue hL (fun i => X i ω) ≤ q} = 1 - (1 - q) ^ L) ∧
    (∀ θ : ℝ × ℝ, 0 < θ.1 → 0 < θ.2 →
      (∀ j : Fin R, p j ∈ Set.Ioo (0 : ℝ) 1) →
      IsMaxOn (betaLogLikelihood (fun j : Fin R => p j))
        {η : ℝ × ℝ | 0 < η.1 ∧ 0 < η.2} θ →
      betaLogLikelihood (fun j : Fin R => p j) θ =
        ∑ j : Fin R, Real.log (betaPDFReal θ.1 θ.2 (p j)) ∧
      beta θ.1 θ.2 = Real.Gamma θ.1 * Real.Gamma θ.2 / Real.Gamma (θ.1 + θ.2) ∧
      betaAdjustedPValue θ pn = (betaMeasure θ.1 θ.2).real {u | u ≤ pn} ∧
      betaAdjustedPValue θ pn ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ θ : ℝ × ℝ, 0 < θ.1 → 0 < θ.2 →
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        betaAdjustedPValue θ q < ε / ((R : ℝ) + 1)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : Ω → ℝ) (θ : ℝ × ℝ),
      0 < θ.1 → 0 < θ.2 → HasLaw U (betaMeasure θ.1 θ.2) μ →
      HasLaw (fun ω => betaAdjustedPValue θ (U ω))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)

end WantedExt.Biology.CisQTLBetaApproximationWanted
