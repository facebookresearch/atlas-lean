/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SiteModelLRT

@[expose] public section

namespace WantedExt.Biology.SiteModelLRTWanted

open Domains.Biology.Phylogenetics.SiteModelLRT
open MathlibExt.Biology.Phylogenetics.CodonModel
open MathlibExt.Probability.Statistics.NestedMixtureLRT
open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open ProbabilityTheory

/-- The leaf-labelled topology, with branch lengths erased. -/
def topology {Lf : Type*} : BranchLengthTree Lf → BranchLengthTree Lf
  | .leaf l => .leaf l
  | .node _ l _ r => .node 0 (topology l) 0 (topology r)

/-- Admissible nuisance parameters on the reference topology and genetic code.
When `estimateFreq = false`, the supplied observed codon frequencies are fixed. -/
def nuisanceSpace {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (D : CodonModelData Lf ι A) (estimateFreq : Bool) : Set (CodonModelData Lf ι A) :=
  {D' | D'.IsAdmissible ∧ topology D'.tree = topology D.tree ∧
    D'.nuc = D.nuc ∧ D'.aa = D.aa ∧ (estimateFreq = false → D'.freq = D.freq)}

/-- Joint site-distribution and nuisance parameters giving every observed site
positive probability, so that its real logarithm is the statistical log-likelihood. -/
def jointSpace {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (M : SiteModel) (D : CodonModelData Lf ι A) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) : Set ((Fin M.dim → ℝ) × CodonModelData Lf ι A) :=
  {p | p.1 ∈ M.space ∧ p.2 ∈ nuisanceSpace D estimateFreq ∧
    ∀ h, 0 < M.siteLik p.2 p.1 (X h)}

/-- Log-likelihood maximized jointly over the site's distribution parameters,
positive branch lengths and κ, and codon frequencies when estimated. -/
noncomputable def jointMaxLogLik {Lf ι A : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (M : SiteModel) (D : CodonModelData Lf ι A) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) : ℝ :=
  sSup ((fun p => M.logLik p.2 p.1 X) '' jointSpace M D estimateFreq X)

/-- The chi-square rejection rule using each model's own joint optimum. -/
def jointLRTRejects {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (M₀ M₁ : SiteModel) (D : CodonModelData Lf ι A) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (a : ℝ) : Prop :=
  ChiSquareLRTRejects (M₁.dim - M₀.dim) a
    (jointMaxLogLik M₀ D estimateFreq X) (jointMaxLogLik M₁ D estimateFreq X)

/-- **Site-model likelihood ratio tests for positive selection.** The tree topology,
genetic code and observed alignment are fixed. Each model separately maximizes
over its ω-distribution parameters, all positive branch lengths and nonnegative κ.
With `estimateFreq = true`, normalized nonnegative codon frequencies are estimated
too; with `estimateFreq = false`, `D.freq` supplies observed frequencies, as in
PAML's `estFreq = 0`. No branch length or κ is fixed to its reference value in `D`.

The reversible Goldman–Yang codon likelihood is computed by pruning; site classes
give a mixture likelihood and independent sites give a sum of log-likelihoods.
M1a has `(p₀, ω₀)`, `0 ≤ p₀ ≤ 1`, `0 < ω₀ < 1`, and a neutral remainder.
M2a adds a class with `ω₂ > 1`. M7 uses positive beta shape parameters and `K`
equally weighted class medians; M8 adds a remainder with `ω_s > 1` to a beta
proportion `0 ≤ p₀ ≤ 1`. The site-distribution dimensions are two and four;
the nuisance parameters are common to both families, giving the stated two
degrees of freedom. Rejection infers positive selection, without asserting that
the underlying process necessarily contains selected sites. A selected class
has positive weight. Critical values round to `5.99` at 5% and `9.21` at 1%.
M0 with `0 < ω ≤ 1` embeds in M1a, which tests heterogeneity without selection.

`hD` requires admissible reference data and `hK` nonempty beta discretization.
`hfit1a` and `hfit7` require a positive-likelihood fit in each null family.
Joint suprema use nonempty, bounded-above log-likelihood images; attainment is
not assumed. Zero-probability fits are excluded: their statistical log-likelihood
is minus infinity, whereas the imported `Real.log` convention gives `log 0 = 0`.

Source: Álvarez-Carretero, Kapli and Yang, *Beginner's Guide on the Use of PAML
to Detect Positive Selection*, Molecular Biology and Evolution (2023),
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution"
and Protocol, "Site Models With Heterogeneous ω Across Sites", Table 3 and its
parameter-count footnote, https://doi.org/10.1093/molbev/msad041. -/
public theorem_wanted siteModel_likelihoodRatioTests
    {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (D : CodonModelData Lf ι A) (hD : D.IsAdmissible)
    (estimateFreq : Bool) (K : ℕ) (hK : 0 < K) {n : ℕ} (X : Fin n → Lf → ι)
    (hfit1a : (jointSpace m1a D estimateFreq X).Nonempty)
    (hfit7 : (jointSpace (m7 K) D estimateFreq X).Nonempty) :
    (∀ (ω : ℝ) (x : Lf → ι),
      IsDetailedBalance D.freq (gyRate D.freq D.nuc D.aa D.κ ω) ∧
      D.siteLik ω x = ∑ s, D.freq s *
        prune (fun l => Pi.single (x l) 1)
          (D.tree.toTree (gyRate D.freq D.nuc D.aa D.κ ω)) s) ∧
    (∀ (M : SiteModel) (θ : Fin M.dim → ℝ) (x : Lf → ι),
      M.siteLik D θ x = ∑ k, M.prop θ k * D.siteLik (M.omega θ k) x) ∧
    (∀ (M : SiteModel) (θ : Fin M.dim → ℝ),
      M.logLik D θ X = ∑ h, Real.log (M.siteLik D θ (X h))) ∧
    (∀ M : SiteModel,
      jointMaxLogLik M D estimateFreq X =
        sSup ((fun p => M.logLik p.2 p.1 X) '' jointSpace M D estimateFreq X)) ∧
    (m1a.dim = 2 ∧ m2a.dim = 4 ∧ (m7 K).dim = 2 ∧ (m8 K).dim = 4) ∧
    (m1a.IsAdmissible ∧ m2a.IsAdmissible ∧
      (m7 K).IsAdmissible ∧ (m8 K).IsAdmissible) ∧
    (m1a.space.Nonempty ∧ m2a.space.Nonempty ∧
      (m7 K).space.Nonempty ∧ (m8 K).space.Nonempty ∧
      (jointSpace m1a D estimateFreq X).Nonempty ∧
      (jointSpace m2a D estimateFreq X).Nonempty ∧
      (jointSpace (m7 K) D estimateFreq X).Nonempty ∧
      (jointSpace (m8 K) D estimateFreq X).Nonempty) ∧
    (BddAbove ((fun p => m1a.logLik p.2 p.1 X) '' jointSpace m1a D estimateFreq X) ∧
      BddAbove ((fun p => m2a.logLik p.2 p.1 X) '' jointSpace m2a D estimateFreq X) ∧
      BddAbove ((fun p => (m7 K).logLik p.2 p.1 X) ''
        jointSpace (m7 K) D estimateFreq X) ∧
      BddAbove ((fun p => (m8 K).logLik p.2 p.1 X) ''
        jointSpace (m8 K) D estimateFreq X)) ∧
    (∀ (D' : CodonModelData Lf ι A) (θ : Fin 2 → ℝ), θ ∈ m1a.space →
      ![θ 0, 1 - θ 0, θ 1, 2] ∈ m2a.space ∧
      ∀ x : Lf → ι,
        m2a.siteLik D' ![θ 0, 1 - θ 0, θ 1, 2] x = m1a.siteLik D' θ x) ∧
    (∀ (D' : CodonModelData Lf ι A) (θ : Fin 2 → ℝ), θ ∈ (m7 K).space →
      ![1, θ 0, θ 1, 2] ∈ (m8 K).space ∧
      ∀ x : Lf → ι,
        (m8 K).siteLik D' ![1, θ 0, θ 1, 2] x = (m7 K).siteLik D' θ x) ∧
    (jointMaxLogLik m1a D estimateFreq X ≤ jointMaxLogLik m2a D estimateFreq X ∧
      jointMaxLogLik (m7 K) D estimateFreq X ≤ jointMaxLogLik (m8 K) D estimateFreq X) ∧
    (∀ θ : Fin 2 → ℝ, θ ∈ m1a.space → ¬ m1a.HasPositiveSelection θ) ∧
    (∀ θ : Fin 2 → ℝ, θ ∈ (m7 K).space → ¬ (m7 K).HasPositiveSelection θ) ∧
    (∀ θ : Fin 4 → ℝ, θ ∈ m2a.space →
      (m2a.HasPositiveSelection θ ↔ θ 0 + θ 1 < 1)) ∧
    (∀ θ : Fin 4 → ℝ, θ ∈ (m8 K).space →
      ((m8 K).HasPositiveSelection θ ↔ θ 0 < 1)) ∧
    (∀ a : ℝ, a ∈ Set.Ioo 0 1 →
      chiSquareCriticalValue 2 a = -2 * Real.log a ∧
      (jointLRTRejects m1a m2a D estimateFreq X a ↔
        chiSquareCriticalValue 2 a <
          2 * (jointMaxLogLik m2a D estimateFreq X - jointMaxLogLik m1a D estimateFreq X)) ∧
      (jointLRTRejects (m7 K) (m8 K) D estimateFreq X a ↔
        chiSquareCriticalValue 2 a <
          2 * (jointMaxLogLik (m8 K) D estimateFreq X -
            jointMaxLogLik (m7 K) D estimateFreq X))) ∧
    (5.99 < chiSquareCriticalValue 2 (5 / 100) ∧
      chiSquareCriticalValue 2 (5 / 100) < 5.995) ∧
    (9.21 < chiSquareCriticalValue 2 (1 / 100) ∧
      chiSquareCriticalValue 2 (1 / 100) < 9.215) ∧
    (∀ ω : ℝ, 0 < ω → ω ≤ 1 →
      ∃ θ ∈ m1a.space, ∀ x : Lf → ι,
        m1a.siteLik D θ x = m0.siteLik D ![ω] x)

end WantedExt.Biology.SiteModelLRTWanted
