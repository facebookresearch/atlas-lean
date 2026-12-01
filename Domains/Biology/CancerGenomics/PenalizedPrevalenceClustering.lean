/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Penalized pairwise-difference clustering of cellular prevalence

CliP models variant read counts as binomial. It fits logit prevalences by a Pearson-type
loss with the **fitted** binomial variance, plus a penalty on each pair of logits. Two logits
belong to the same cluster exactly when their fitted prevalences agree (`Real.sigmoid_inj`).
The penalty is a parameter: in particular it need not be convex (MCP and SCAD are options).
The paper selects the tuning parameter and
merges small clusters after fitting; neither operation is part of the objective.

We distinguish this profile fit from quadratic clustering of already estimated prevalences.
Only the latter has a fixed-weight squared-error loss and an absolute-difference penalty.
Its mean-preservation and complete-fusion conclusions are not statements about CliP.

## Reference

S. C. Dentro, I. Leshchiner, K. Haase et al., “Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes”, *Cell* 184(8) (2021), 2239–2254.e39,
<https://doi.org/10.1016/j.cell.2021.03.009>. STAR Methods, “CliP (Clonal structure
identification through Penalizing on pairwise difference)”, by K. Yu, H. Zhu and W. Wang.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering

open Finset Set MathlibExt.Biology.CancerGenomics.Absolute

noncomputable section

/-- CliP read counts and the clonal total copy number at one SNV. -/
structure Variant where
  /-- Total number of reads. -/
  depth : ℕ
  /-- Reads supporting the variant allele. -/
  reads : ℕ
  /-- Clonal total copy number. -/
  copies : ℕ
  depth_pos : 0 < depth
  reads_le : reads ≤ depth

/-- Nearest integer multiplicity, floored at one. At a half-integer `round` rounds up. -/
def multiplicity (ρ : ℝ) (v : Variant) : ℤ :=
  max 1 (round (v.reads / ((v.depth : ℝ) * ρ) * mixCopy ρ v.copies))

/-- Model VAF: cellular prevalence times multiplicity divided by mixture copy number.
Unlike a cancer cell fraction, cellular prevalence does not acquire another purity factor. -/
def expectedVAF (ρ : ℝ) (v : Variant) (ω : ℝ) : ℝ :=
  Real.sigmoid ω * (multiplicity ρ v : ℝ) / mixCopy ρ v.copies

/-- Binomial probability of the observed count. The raw VAF formula can exceed one,
so a value in the closed probability interval is required, including at either endpoint. -/
def readLikelihood (ρ : ℝ) (v : Variant) (ω : ℝ) (_h : expectedVAF ρ v ω ∈ Set.Icc 0 1) : ℝ :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf v.depth (expectedVAF ρ v ω) v.reads

/-- Every likelihood admitted by the probability-facing API is nonnegative. -/
theorem readLikelihood_nonneg {ρ ω : ℝ} (v : Variant) (h : expectedVAF ρ v ω ∈ Set.Icc 0 1) :
    0 ≤ readLikelihood ρ v ω h :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf_nonneg h.1 h.2 v.reads

/-- Every interior fitted VAF assigns strictly positive probability to the observation. -/
theorem readLikelihood_pos {ρ ω : ℝ} (v : Variant) (h : expectedVAF ρ v ω ∈ Set.Ioo 0 1) :
    0 < readLikelihood ρ v ω ⟨h.1.le, h.2.le⟩ :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf_pos h.1 h.2 v.reads_le

/-- CliP's per-variant fidelity before the factor `1/2`. Its statistical domain is `0 < θ < 1`. -/
def profileTerm (v : Variant) (θ : ℝ) : ℝ :=
  v.depth * (θ - v.reads / (v.depth : ℝ)) ^ 2 / (θ * (1 - θ))

/-- The paper's penalized profile objective on logit prevalences. We keep the printed
`i ≤ j` convention; its diagonal is zero for all the named penalties. -/
def clipObjective {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : ℝ :=
  (∑ i, profileTerm (v i) (expectedVAF ρ (v i) (ω i))) / 2 +
    ∑ i, ∑ j ∈ Finset.Ici i, penalty |ω i - ω j|

/-- A CliP fit minimizes the profile objective over logits with admissible binomial variances. -/
def IsClipFit {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : Prop :=
  let D := {u : Fin n → ℝ | ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1}
  ρ ∈ Set.Ioc 0 1 ∧ ω ∈ D ∧ IsMinOn (clipObjective ρ v penalty) D ω

/-- When all empirical VAFs are attainable in the interior, an unpenalized CliP fit is
exactly a coordinatewise match to those VAFs. Attainability matters for finite logits. -/
theorem clipFit_zero_iff {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) (v : Fin n → Variant)
    (u : Fin n → ℝ) (hu : ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1)
    (hy : ∀ i, expectedVAF ρ (v i) (u i) = (v i).reads / ((v i).depth : ℝ))
    (ω : Fin n → ℝ) (hω : ∀ i, expectedVAF ρ (v i) (ω i) ∈ Set.Ioo 0 1) :
    IsClipFit ρ v (fun _ => 0) ω ↔
      ∀ i, expectedVAF ρ (v i) (ω i) = (v i).reads / ((v i).depth : ℝ) := by
  have hn (z : Fin n → ℝ) (hz : ∀ i, expectedVAF ρ (v i) (z i) ∈ Set.Ioo 0 1) (i : Fin n) :
      0 ≤ profileTerm (v i) (expectedVAF ρ (v i) (z i)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (hz i).1.le (sub_nonneg.mpr (hz i).2.le))
  constructor
  · intro h i
    have hle : clipObjective ρ v (fun _ => 0) ω ≤ clipObjective ρ v (fun _ => 0) u := h.2.2 hu
    simp only [clipObjective, profileTerm, hy, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, sum_const_zero, add_zero] at hle
    have hterm := single_le_sum (fun j _ => hn ω hω j) (mem_univ i)
    have hzero : profileTerm (v i) (expectedVAF ρ (v i) (ω i)) = 0 := by
      apply le_antisymm _ (hn ω hω i); unfold profileTerm at *; linarith only [hle, hterm]
    have hd := mul_pos (hω i).1 (sub_pos.mpr (hω i).2)
    have hh := (div_eq_zero_iff.mp hzero).resolve_right hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
      (Nat.cast_ne_zero.mpr (v i).depth_pos.ne')))
  · intro h
    refine ⟨hρ, hω, ?_⟩
    intro z hz
    simpa [clipObjective, profileTerm, h] using div_nonneg (sum_nonneg fun i _ => hn z hz i)
      (by norm_num : (0 : ℝ) ≤ 2)

end

end Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
