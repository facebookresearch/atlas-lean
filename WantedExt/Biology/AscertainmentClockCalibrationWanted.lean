/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.AscertainmentClockCalibrationWanted

open MeasureTheory MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- A biallelic site records an allele for each sampled individual. -/
abbrev SitePattern (m : ℕ) := Fin m → Bool

/-- Patterns constant across all sampled individuals. -/
noncomputable def constantPatterns (m : ℕ) : Finset (SitePattern m) := by
  classical
  exact Finset.univ.filter fun x => ∃ b : Bool, ∀ i, x i = b

/-- Patterns retained after removing constant sites. -/
def variablePatterns (m : ℕ) : Set (SitePattern m) :=
  {x | x ∉ constantPatterns m}

/-- Species-tree vertices identified by their descendant-species clusters. -/
abbrev TreeNode {n : ℕ} (T : SpeciesTree n) := {c // c ∈ T.clusters}

/-- No species label occurs in both daughter subtrees. -/
def DistinctTaxa {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => DistinctTaxa l ∧ DistinctTaxa r ∧ Disjoint l.taxa r.taxa

/-- An edge from a parent vertex to either daughter vertex. -/
def IsBranch {n : ℕ} (T : SpeciesTree n) (parent child : Finset (Fin n)) : Prop :=
  match T with
  | .leaf _ => False
  | .node l r _ =>
      (parent = T.taxa ∧ (child = l.taxa ∨ child = r.taxa)) ∨
        IsBranch l parent child ∨ IsBranch r parent child

/-- Parameters of the SNP site model: a species tree on `n` species, the species of each of the `m`
sampled lineages, a substitution height and a population-size parameter θ at each vertex, and a
mutation model. Substitution heights are supplied separately from the tree's stored coalescent-unit
lengths; pendant edges are differences of vertex heights. -/
structure SNPParameters (n m : ℕ) (MutationModel : Type) where
  tree : SpeciesTree n
  sampleSpecies : Fin m → Fin n
  substitutionHeight : TreeNode tree → ℝ
  theta : TreeNode tree → ℝ
  mutationModel : MutationModel

/-- For a law `p` on site patterns, the probability that a site is kept when constant sites are
removed: one minus the total `p`-mass of the constant patterns. -/
noncomputable def retentionProbability {m : ℕ} (p : PMF (SitePattern m)) : ℝ :=
  1 - ∑ x ∈ constantPatterns m, (p x).toReal

/-- Absolute age corresponding to a vertex's height in expected substitutions. -/
noncomputable def absoluteAge {n m : ℕ} {MutationModel : Type}
    (ψ : SNPParameters n m MutationModel) (κ : ℝ) (v : TreeNode ψ.tree) : ℝ :=
  ψ.substitutionHeight v / κ

/-- Per-generation mutation rate, with `g` generations per unit of absolute time. -/
noncomputable def perGenerationRate (κ g : ℝ) : ℝ := κ / g

/-- Diploid effective population size from the population mutation parameter. -/
noncomputable def effectivePopulationSize (θ κ g : ℝ) : ℝ :=
  θ / (4 * perGenerationRate κ g)

/-- The clock-rate prior with Lebesgue density `c / κ` on positive rates. -/
noncomputable def clockPrior (c : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun κ => ENNReal.ofReal (c / κ)

/-- Ascertainment conditioning divides each retained biallelic-site probability by its
positive retention probability; conditioning an independent joint marker law on all sites
being variable gives the product likelihood with the inverse retention factor to power `S`.
The supplied site law includes the species tree, sampled individuals, population parameters,
and mutation model; it is not the coalescent module's gene-tree cluster-event law.

Strict-clock absolute ages and branch durations are substitution heights and their
differences divided by the positive rate. The positive-rate prior has density proportional
to `1 / κ`, is invariant under rescaling (including the Jacobian), and has infinite mass.
For fixed substitution heights, one exact positive internal-node age identifies the rate
uniquely. Dividing that rate by positive generations per unit time gives the per-generation
mutation rate and recovers diploid effective population sizes.

The finite sample, unique species labels, nonnegative ordered heights, normalized `PMF` laws,
independent joint masses, positive conditioning mass, and positive rates make the probability
and scale conventions explicit. Calibration
here is an exact age, rather than an uncertain age distribution. Stored coalescent-unit
lengths are never interpreted as substitution lengths. Division is totalized outside the
positive parameter domain; no interpretation there is asserted.

Sources: Stange et al., Systematic Biology 67 (2018), 681–699, SNAPP analysis settings and
experiments 4–5, https://doi.org/10.1093/sysbio/syy006; Bryant et al., Molecular Biology and
Evolution 29 (2012), 1917–1932, https://doi.org/10.1093/molbev/mss086. -/
public theorem_wanted ascertainment_likelihood_and_clock_calibration
    (n m S : ℕ) (MutationModel : Type) (ψ : SNPParameters n m MutationModel)
    (siteLaw : SNPParameters n m MutationModel → PMF (SitePattern m))
    (joint : PMF (Fin S → SitePattern m))
    (h_samples : 2 ≤ m)
    (h_tree : ψ.tree.NonnegLengths)
    (h_distinct : DistinctTaxa ψ.tree)
    (h_taxa : ψ.tree.taxa = Finset.univ)
    (h_sampleSpecies : ∀ i, ψ.sampleSpecies i ∈ ψ.tree.taxa)
    (h_heights : ∀ v, 0 ≤ ψ.substitutionHeight v)
    (h_order : ∀ parent child : TreeNode ψ.tree,
      IsBranch ψ.tree parent.val child.val →
        ψ.substitutionHeight child ≤ ψ.substitutionHeight parent)
    (h_theta : ∀ v, 0 < ψ.theta v)
    (h_independent : ∀ xs, joint xs = ∏ s, siteLaw ψ (xs s))
    (h_retention : 0 < retentionProbability (siteLaw ψ))
    (κ g c A : ℝ) (v₀ : TreeNode ψ.tree)
    (hκ : 0 < κ) (hg : 0 < g) (hc : 0 < c) (hA : 0 < A)
    (h_internal : 2 ≤ v₀.val.card)
    (h_calibration : absoluteAge ψ κ v₀ = A) :
    ∃ h_site : ∃ x ∈ variablePatterns m, x ∈ (siteLaw ψ).support,
    ∃ h_joint : ∃ xs ∈ {ys | ∀ s, ys s ∈ variablePatterns m}, xs ∈ joint.support,
      ((siteLaw ψ).toOuterMeasure (variablePatterns m)).toReal =
        retentionProbability (siteLaw ψ) ∧
      (∀ x ∈ variablePatterns m,
        (((siteLaw ψ).filter (variablePatterns m) h_site) x).toReal =
          (siteLaw ψ x).toReal / retentionProbability (siteLaw ψ)) ∧
      (∀ xs : Fin S → SitePattern m, (∀ s, xs s ∈ variablePatterns m) →
        ((joint.filter {ys | ∀ s, ys s ∈ variablePatterns m} h_joint) xs).toReal =
          (∏ s, (siteLaw ψ (xs s)).toReal) *
            retentionProbability (siteLaw ψ) ^ (-(S : ℤ))) ∧
      (∀ v, absoluteAge ψ κ v = ψ.substitutionHeight v / κ) ∧
      (∀ parent child : TreeNode ψ.tree,
        IsBranch ψ.tree parent.val child.val →
        0 ≤ absoluteAge ψ κ parent - absoluteAge ψ κ child ∧
        (ψ.substitutionHeight parent - ψ.substitutionHeight child) / κ =
          absoluteAge ψ κ parent - absoluteAge ψ κ child) ∧
      clockPrior c Set.univ = ⊤ ∧
      (∀ a : ℝ, 0 < a →
        Measure.map (fun κ => a * κ) (clockPrior c) = clockPrior c) ∧
      κ = ψ.substitutionHeight v₀ / A ∧
      (∀ κ' : ℝ, 0 < κ' → absoluteAge ψ κ' v₀ = A → κ' = κ) ∧
      perGenerationRate κ g = κ / g ∧
      0 < perGenerationRate κ g ∧
      (∀ v, effectivePopulationSize (ψ.theta v) κ g =
          ψ.theta v / (4 * perGenerationRate κ g) ∧
        effectivePopulationSize (ψ.theta v) κ g = ψ.theta v * g / (4 * κ) ∧
        0 < effectivePopulationSize (ψ.theta v) κ g)

end WantedExt.Biology.AscertainmentClockCalibrationWanted
