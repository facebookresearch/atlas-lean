/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AnnotationInformedFineMapping

/-!
# Tests for annotation-informed hierarchical cis-eQTL fine-mapping

A gene with three samples and two candidates in perfect LD has unequal annotations and a
two-component effect prior with singular and nonsingular covariances. The tests cover the
analytical likelihood, probability normalization, fitting objective, posterior ordering and
both boundaries of the null prior.

Two genes with different expression data and candidate genotypes share a varying annotation
effect. Their tests expand the summed fitting objective, decompose the product likelihood and
identify the same maximizers as the objective.

Source: J.-B. Veyrieras et al., "High-resolution mapping of expression-QTLs yields insight into
human gene regulation", PLoS Genetics 4 (2008), e1000214, Methods, "Hierarchical Model", Equations
(2)–(10), and "Posterior Probabilities", Equation (12),
https://doi.org/10.1371/journal.pgen.1000214.
-/

namespace DomainsTest.Biology.AnnotationInformedFineMapping

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open WantedExt.Biology.AnnotationInformedFineMappingWanted
open scoped NNReal

private noncomputable def effects : EffectPrior 2 where
  weights := ⟨fun _ => 1 / 2, by intro r; norm_num, by norm_num [Fin.sum_univ_two]⟩
  mean r := if r = 0 then toLp 2 ![1, (1 / 2 : ℝ)] else toLp 2 ![2, (-1 / 2 : ℝ)]
  covariance r := if r = 0 then 0 else 1
  covariance_posSemidef r := by
    split
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.one

private def genotypes : Fin 2 → Fin 3 → Fin 3 := fun _ => ![0, 1, 2]

private def annotations : Fin 2 → Fin 1 → Bool := fun j _ => decide (j = 1)

private noncomputable def scores : Fin 1 → ℝ := fun _ => Real.log 2

private noncomputable def expression : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, -1, 2]

local notation "model" =>
  annotationInformedHierarchicalModel (Set.Icc (0 : ℝ) 1) 1 1
    (fun _ => 3) (fun _ => 2) (fun _ => 2) (fun _ => Nat.zero_lt_succ 1)
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 0)
    (fun _ => genotypes) (fun _ => annotations) (fun _ => expression)
    Subtype.val Subtype.property (fun _ => scores) (fun _ _ _ => effects)

private noncomputable def evidence (j : Fin 2) : ℝ :=
  bayesFactor 1 0 (genotypes j) effects expression

private noncomputable def likelihood (p : ℝ) : ℝ :=
  geneLikelihood 1 0 p scores annotations genotypes (fun _ => effects) expression

private noncomputable def ratio (p : ℝ) : ℝ :=
  p + (1 - p) * ∑ j, annotationPrior scores annotations j * evidence j

private noncomputable def posterior (p : ℝ) (s : Option (Fin 2)) : ℝ :=
  statePosterior 1 0 p scores annotations genotypes (fun _ => effects) expression s

private theorem annotation_probabilities :
    annotationPrior scores annotations 0 = 1 / 3 ∧
    annotationPrior scores annotations 1 = 2 / 3 := by
  norm_num [annotationPrior, annotationScore, scores, annotations,
    Fin.sum_univ_one, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem analytical_likelihood (j : Fin 2) :
    alternativeLikelihood 1 0 (genotypes j) effects expression =
      ∑ r, effects.weights r * multivariateGaussianPDFReal
        (toLp 2 (fun _ => 0) + toEuclideanLin (design (genotypes j)) (effects.mean r))
        (design (genotypes j) * effects.covariance r * (design (genotypes j))ᵀ +
          ((1 : ℝ≥0)⁻¹ : ℝ≥0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) expression := by
  exact model.1 ⟨1 / 4, by norm_num⟩ 0 j

private theorem positive_evidence (j : Fin 2) : 0 < evidence j := by
  exact model.2.1 ⟨1 / 4, by norm_num⟩ 0 j

private theorem gene_ratio (p : Set.Icc (0 : ℝ) 1) :
    likelihood p.val / nullLikelihood 1 0 expression = ratio p.val := by
  exact model.2.2.2.1 p 0

private theorem objective_decomposition (p : Set.Icc (0 : ℝ) 1) :
    Real.log (likelihood p.val) = Real.log (nullLikelihood 1 0 expression) +
      Real.log (ratio p.val) := by
  simpa only [Fin.prod_univ_one, Fin.sum_univ_one, likelihood, ratio, evidence] using model.2.2.2.2.1 p

private theorem objective_maximizers (p : Set.Icc (0 : ℝ) 1) :
    IsMaxOn (fun q : Set.Icc (0 : ℝ) 1 => Real.log (likelihood q.val)) Set.univ p ↔
      IsMaxOn (fun q : Set.Icc (0 : ℝ) 1 => Real.log (ratio q.val)) Set.univ p := by
  simpa only [Fin.prod_univ_one, Fin.sum_univ_one, likelihood, ratio, evidence] using model.2.2.2.2.2.1 p

private theorem posterior_normalization (p : Set.Icc (0 : ℝ) 1) :
    ∑ s, posterior p.val s = 1 := by
  classical
  obtain ⟨w, _, hw, _, _⟩ := model.2.2.2.2.2.2.1 p 0
  change ∑ s, statePosterior 1 0 p.val scores annotations genotypes (fun _ => effects) expression s = 1
  simp_rw [hw]
  apply sum_pip
  intro s
  cases s with
  | none => exact zero_lt_one
  | some j => exact positive_evidence j

private theorem posterior_annotation_ratio (p : Set.Icc (0 : ℝ) 1) :
    posterior p.val (some 1) = 2 * posterior p.val (some 0) := by
  obtain ⟨_, _, _, hs, _⟩ := model.2.2.2.2.2.2.1 p 0
  change statePosterior 1 0 p.val scores annotations genotypes (fun _ => effects) expression (some 1) =
    2 * statePosterior 1 0 p.val scores annotations genotypes (fun _ => effects) expression (some 0)
  dsimp only at hs
  rw [hs 1, hs 0, annotation_probabilities.1, annotation_probabilities.2]
  change (1 - p.val) * (2 / 3) * evidence 1 / ratio p.val =
    2 * ((1 - p.val) * (1 / 3) * evidence 0 / ratio p.val)
  have he : evidence 1 = evidence 0 := rfl
  rw [he]
  ring

private theorem strict_annotation_order (p : Set.Icc (0 : ℝ) 1) (hp : p.val < 1) :
    posterior p.val (some 0) < posterior p.val (some 1) := by
  apply (model.2.2.2.2.2.2.2.1 p 0 0 1 rfl).2 hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [annotationScore, scores, annotations, Fin.sum_univ_one] using hlog

private theorem weak_annotation_order (p : Set.Icc (0 : ℝ) 1) :
    posterior p.val (some 0) ≤ posterior p.val (some 1) := by
  apply (model.2.2.2.2.2.2.2.1 p 0 0 1 rfl).1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [annotationScore, scores, annotations, Fin.sum_univ_one] using hlog.le

private theorem interior_posterior : posterior (1 / 4) (some 0) < posterior (1 / 4) (some 1) := by
  exact strict_annotation_order ⟨1 / 4, by norm_num⟩ (by norm_num)

private theorem null_prior_boundary (j : Fin 2) : posterior 1 (some j) = 0 := by
  exact model.2.2.2.2.2.2.2.2 ⟨1, by norm_num⟩ 0 rfl j

private theorem causal_prior_boundary : posterior 0 none = 0 := by
  obtain ⟨_, _, _, _, hn⟩ := model.2.2.2.2.2.2.1 ⟨0, by norm_num⟩ 0
  simpa only [zero_div, posterior] using hn

private abbrev Parameters := Set.Icc (0 : ℝ) 1 × ℝ

private def geneGenotypes (k j : Fin 2) : Fin 3 → Fin 3 :=
  if k = 0 then if j = 0 then ![0, 1, 2] else ![2, 0, 1]
  else if j = 0 then ![1, 2, 0] else ![0, 2, 1]

private noncomputable def geneExpression (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then expression else toLp 2 ![2, 0, -1]

private noncomputable def sharedScores (θ : Parameters) : Fin 1 → ℝ := fun _ => θ.2

local notation "twoGeneModel" =>
  annotationInformedHierarchicalModel Parameters 2 1
    (fun _ => 3) (fun _ => 2) (fun _ => 2) (fun _ => Nat.zero_lt_succ 1)
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 0)
    geneGenotypes (fun _ => annotations) geneExpression
    (fun θ => Subtype.val (Prod.fst θ)) (fun θ => Subtype.property (Prod.fst θ))
    sharedScores (fun _ _ _ => effects)

private noncomputable def geneEvidence (k j : Fin 2) : ℝ :=
  bayesFactor 1 0 (geneGenotypes k j) effects (geneExpression k)

private noncomputable def geneRatio (θ : Parameters) (k : Fin 2) : ℝ :=
  θ.1.val + (1 - θ.1.val) *
    ∑ j, annotationPrior (sharedScores θ) annotations j * geneEvidence k j

private noncomputable def geneProbability (θ : Parameters) (k : Fin 2) : ℝ :=
  geneLikelihood 1 0 θ.1.val (sharedScores θ) annotations (geneGenotypes k)
    (fun _ => effects) (geneExpression k)

private noncomputable def summedObjective (θ : Parameters) : ℝ :=
  ∑ k, Real.log (geneRatio θ k)

private theorem different_gene_data : geneExpression 0 ≠ geneExpression 1 := by
  intro h
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  norm_num [geneExpression, expression] at h0

private theorem shared_annotation_probabilities (θ : Parameters) :
    annotationPrior (sharedScores θ) annotations 0 = 1 / (1 + Real.exp θ.2) ∧
    annotationPrior (sharedScores θ) annotations 1 =
      Real.exp θ.2 / (1 + Real.exp θ.2) := by
  simp [annotationPrior, annotationScore, sharedScores, annotations,
    Fin.sum_univ_two]

private theorem varying_annotation_prior (k : Fin 2) :
    annotationPrior (sharedScores (⟨1 / 4, by norm_num⟩, 0)) annotations 1 = 1 / 2 ∧
    annotationPrior (sharedScores (⟨1 / 4, by norm_num⟩, Real.log 2)) annotations 1 =
      2 / 3 ∧
    geneRatio (⟨1 / 4, by norm_num⟩, Real.log 2) k =
      1 / 4 + (3 / 4) * ((1 / 3) * geneEvidence k 0 + (2 / 3) * geneEvidence k 1) := by
  norm_num [geneRatio, annotationPrior, annotationScore, sharedScores, annotations,
    Fin.sum_univ_one, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem two_gene_ratios (θ : Parameters) (k : Fin 2) :
    geneProbability θ k / nullLikelihood 1 0 (geneExpression k) = geneRatio θ k := by
  exact twoGeneModel.2.2.2.1 θ k

private theorem summed_objective (θ : Parameters) :
    summedObjective θ =
      Real.log (θ.1.val + (1 - θ.1.val) *
        (1 / (1 + Real.exp θ.2) * geneEvidence 0 0 +
          Real.exp θ.2 / (1 + Real.exp θ.2) * geneEvidence 0 1)) +
      Real.log (θ.1.val + (1 - θ.1.val) *
        (1 / (1 + Real.exp θ.2) * geneEvidence 1 0 +
          Real.exp θ.2 / (1 + Real.exp θ.2) * geneEvidence 1 1)) := by
  simp only [summedObjective, Fin.sum_univ_two, geneRatio,
    (shared_annotation_probabilities θ).1, (shared_annotation_probabilities θ).2]

private theorem two_gene_decomposition (θ : Parameters) :
    Real.log (geneProbability θ 0 * geneProbability θ 1) =
      (Real.log (nullLikelihood 1 0 (geneExpression 0)) +
        Real.log (nullLikelihood 1 0 (geneExpression 1))) + summedObjective θ := by
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, geneProbability, summedObjective,
    geneRatio, geneEvidence] using twoGeneModel.2.2.2.2.1 θ

private theorem two_gene_maximizers (θ : Parameters) :
    IsMaxOn (fun q : Parameters => Real.log (geneProbability q 0 * geneProbability q 1))
      Set.univ θ ↔ IsMaxOn summedObjective Set.univ θ := by
  change _ ↔ IsMaxOn (fun q => summedObjective q) Set.univ θ
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, geneProbability, summedObjective,
    geneRatio, geneEvidence] using twoGeneModel.2.2.2.2.2.1 θ

end DomainsTest.Biology.AnnotationInformedFineMapping
