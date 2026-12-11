/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SiteModelLRT

/-!
# Site-model likelihood ratio tests with joint maximization

The tests of positive selection among codon sites compare the nearly neutral model M1a with
M2a, and the beta model M7 with M8 (`Domains.Biology.Phylogenetics.SiteModelLRT`). In practice
each model is fitted by maximizing its log-likelihood jointly over the parameters of its
`ω` distribution and the parameters every model shares: the branch lengths of the tree, whose
topology is fixed, the transition/transversion ratio `κ` and, when they are estimated, the codon
frequencies (`nuisanceSpace`). The joint fits that give every observed site a positive
probability form `jointSpace`, the maximized log-likelihood is `jointMaxLogLik` and the
chi-square test on it is `jointLRTRejects`.

## Main results

* `siteModel_likelihoodRatioTests`: the facts the two tests rest on, with joint maximization:
  the codon likelihood is a reversible model computed by pruning; the site models are mixtures
  with 2 and 4 free parameters of the `ω` distribution; M1a is M2a and M7 is M8 with an empty
  selected class, so each alternative has a positive-likelihood fit and a joint maximum at least
  that of its null model; the joint log-likelihoods of the four models are bounded above; only
  M2a and M8 have a class with `ω > 1`; both tests have 2 degrees of freedom, with critical
  values `5.99` at `5%` and `9.21` at `1%`; and M0 with `ω ≤ 1` is a case of M1a.

## Implementation notes

The declarations keep the names they had as wanted statements. The facts for a fixed tree,
`κ` and codon frequencies are those of `Domains.Biology.Phylogenetics.SiteModelLRT`. The joint
versions are derived here: a joint fit of M1a or M7 with its nuisance parameters gives a joint
fit of M2a or M8 with the same nuisance parameters and the same site likelihoods, and the joint
log-likelihoods are bounded above, since each fit has admissible codon model data and
`SiteModel.logLik_nonpos` bounds its log-likelihood by `0`.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041,
  doi:10.1093/molbev/msad041, section "Detection of Adaptive Molecular Evolution Under Models of
  Codon Substitution", Table 1, and Protocol, "Site Models With Heterogeneous ω Across Sites",
  Table 3 and its notes.
-/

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

variable {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

private theorem logLik_eq_sum (M : SiteModel) (D : CodonModelData Lf ι A) (θ : Fin M.dim → ℝ)
    {n : ℕ} (X : Fin n → Lf → ι) : M.logLik D θ X = ∑ h, Real.log (M.siteLik D θ (X h)) :=
  rfl

private theorem extend_m1a_mem {θ : Fin 2 → ℝ} (hθ : θ ∈ m1a.space) :
    ![θ 0, 1 - θ 0, θ 1, 2] ∈ m2a.space := by
  obtain ⟨h0, h1, h2, h3⟩ := hθ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

private theorem extend_m7_mem {K : ℕ} {θ : Fin 2 → ℝ} (hθ : θ ∈ (m7 K).space) :
    ![1, θ 0, θ 1, 2] ∈ (m8 K).space := by
  obtain ⟨hp, hq⟩ := hθ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- A joint fit of M1a gives a joint fit of M2a with the same nuisance parameters and the same
log-likelihood. -/
private theorem jointSpace_m1a_to_m2a {D : CodonModelData Lf ι A} {estimateFreq : Bool} {n : ℕ}
    {X : Fin n → Lf → ι} {p : (Fin 2 → ℝ) × CodonModelData Lf ι A}
    (hp : p ∈ jointSpace m1a D estimateFreq X) :
    ((![p.1 0, 1 - p.1 0, p.1 1, 2], p.2) : (Fin 4 → ℝ) × CodonModelData Lf ι A) ∈
        jointSpace m2a D estimateFreq X ∧
      m2a.logLik p.2 ![p.1 0, 1 - p.1 0, p.1 1, 2] X = m1a.logLik p.2 p.1 X := by
  obtain ⟨hθ, hnu, hpos⟩ := hp
  refine ⟨⟨extend_m1a_mem hθ, hnu, fun h => ?_⟩, ?_⟩
  · rw [siteLik_m2a_extend]
    exact hpos h
  · rw [logLik_eq_sum, logLik_eq_sum]
    simp only [siteLik_m2a_extend]

/-- A joint fit of M7 gives a joint fit of M8 with the same nuisance parameters and the same
log-likelihood. -/
private theorem jointSpace_m7_to_m8 {K : ℕ} {D : CodonModelData Lf ι A} {estimateFreq : Bool}
    {n : ℕ} {X : Fin n → Lf → ι} {p : (Fin 2 → ℝ) × CodonModelData Lf ι A}
    (hp : p ∈ jointSpace (m7 K) D estimateFreq X) :
    ((![1, p.1 0, p.1 1, 2], p.2) : (Fin 4 → ℝ) × CodonModelData Lf ι A) ∈
        jointSpace (m8 K) D estimateFreq X ∧
      (m8 K).logLik p.2 ![1, p.1 0, p.1 1, 2] X = (m7 K).logLik p.2 p.1 X := by
  obtain ⟨hθ, hnu, hpos⟩ := hp
  refine ⟨⟨extend_m7_mem hθ, hnu, fun h => ?_⟩, ?_⟩
  · rw [siteLik_m8_extend]
    exact hpos h
  · rw [logLik_eq_sum, logLik_eq_sum]
    simp only [siteLik_m8_extend]

/-- The joint log-likelihoods of an admissible site model are bounded above. -/
private theorem bddAbove_joint {M : SiteModel} (hM : M.IsAdmissible) (D : CodonModelData Lf ι A)
    (estimateFreq : Bool) {n : ℕ} (X : Fin n → Lf → ι) :
    BddAbove ((fun p => M.logLik p.2 p.1 X) '' jointSpace M D estimateFreq X) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, ⟨hθ, hnu, -⟩, rfl⟩
  exact SiteModel.logLik_nonpos hM hnu.1 hθ X

-- The statement keeps the hypothesis `hD` of the wanted statement; the proof does not use it, as
-- every joint fit carries admissible codon model data of its own.
set_option linter.unusedVariables false in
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
theorem siteModel_likelihoodRatioTests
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
        m1a.siteLik D θ x = m0.siteLik D ![ω] x) := by
  have hb2 := bddAbove_joint isAdmissible_m2a D estimateFreq X
  have hb8 := bddAbove_joint (isAdmissible_m8 hK) D estimateFreq X
  refine ⟨fun ω x => ⟨isDetailedBalance_gyRate D.freq D.nuc D.aa D.κ ω,
      D.siteLik_eq_sum_prune ω x⟩, fun M θ x => rfl, fun M θ => rfl, fun M => rfl,
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨isAdmissible_m1a, isAdmissible_m2a, isAdmissible_m7 hK, isAdmissible_m8 hK⟩,
    ⟨⟨![1 / 2, 1 / 2], by norm_num⟩, ⟨![0, 0, 1 / 2, 2], by norm_num⟩, ⟨![1, 1], by norm_num⟩,
      ⟨![1, 1, 1, 2], by norm_num⟩, hfit1a,
      hfit1a.elim fun p hp => ⟨_, (jointSpace_m1a_to_m2a hp).1⟩, hfit7,
      hfit7.elim fun p hp => ⟨_, (jointSpace_m7_to_m8 hp).1⟩⟩,
    ⟨bddAbove_joint isAdmissible_m1a D estimateFreq X, hb2,
      bddAbove_joint (isAdmissible_m7 hK) D estimateFreq X, hb8⟩,
    fun D' θ hθ => ⟨extend_m1a_mem hθ, fun x => siteLik_m2a_extend D' θ x⟩,
    fun D' θ hθ => ⟨extend_m7_mem hθ, fun x => siteLik_m8_extend K D' θ x⟩,
    ⟨sSup_image_le_sSup_image_of_nested hfit1a hb2 fun p hp =>
        ⟨_, (jointSpace_m1a_to_m2a hp).1, (jointSpace_m1a_to_m2a hp).2⟩,
      sSup_image_le_sSup_image_of_nested hfit7 hb8 fun p hp =>
        ⟨_, (jointSpace_m7_to_m8 hp).1, (jointSpace_m7_to_m8 hp).2⟩⟩,
    fun θ hθ => not_hasPositiveSelection_m1a hθ, fun θ hθ => not_hasPositiveSelection_m7 hθ,
    fun θ hθ => hasPositiveSelection_m2a_iff hθ, fun θ hθ => hasPositiveSelection_m8_iff hθ,
    fun a ha => ⟨chiSquareCriticalValue_two ha, Iff.rfl, Iff.rfl⟩,
    chiSquareCriticalValue_two_five_percent, chiSquareCriticalValue_two_one_percent,
    fun ω h0 h1 => ?_⟩
  obtain ⟨θ, hθ, h⟩ := exists_m1a_siteLik_eq_m0 (Lf := Lf) (ι := ι) (α := A) h0 h1
  exact ⟨θ, hθ, fun x => h D x⟩

end WantedExt.Biology.SiteModelLRTWanted
