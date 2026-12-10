/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.ConsensusNMFPrograms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Checks of single-cell consensus program fits

Three cells have counts `(1,3)`, `(2,6)` and `(3,9)`. Only the first gene is selected for
factorization. Two seed-indexed, exact rank-one replicates yield identical directions. A strict
zero cutoff therefore keeps neither, while a positive cutoff keeps both. The all-gene refit
must recover 750,000 TPM for the unselected gene. At this rank the reconstruction is exact,
but its silhouette is undefined.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace DomainsTest.Biology.Bioinformatics.ConsensusNMFPrograms

open Domains.Biology.Bioinformatics.ConsensusNMFPrograms
open Domains.Biology.Omics.ConsensusNMF
open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)
open Cslib.MachineLearning.Clustering (localDensity retained meanSilhouette)
open Cslib.MachineLearning.KMeans (CentroidPartition centroid)
open Cslib.MachineLearning.NMF (objective)
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_eq_div)
open MathlibExt.Probability.FiniteProbability
  (sampleVarUnbiased sampleVarUnbiased_eq_sum_div sampleMean_eq_sum_div)

private def counts (i : Fin 3) (m : Bool) : NNReal :=
  if m then 3 * (i.val + 1) else i.val + 1

private theorem sd_selected : Real.sqrt (sampleVarUnbiased fun i => (counts i false : ℝ)) = 1 := by
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, counts, Fin.sum_univ_three,
    Real.sqrt_eq_iff_eq_sq]

private def genes : Unit ↪ {m // 0 < Real.sqrt (sampleVarUnbiased fun i => (counts i m : ℝ))} where
  toFun _ := ⟨false, sd_selected ▸ zero_lt_one⟩
  inj' _ _ _ := Subsingleton.elim _ _

private abbrev expr (i : Fin 3) (j : Unit) := scaledCounts (fun i m => (counts i m : ℝ)) i (genes j)

private theorem expr_eq (i : Fin 3) (j : Unit) : expr i j = (i.val : ℝ) + 1 := by
  change (counts i false : ℝ) / Real.sqrt (sampleVarUnbiased fun a => (counts a false : ℝ)) = _
  rw [sd_selected]
  simp [counts]

private def replicate (_ : Bool) : Replicate (K := Unit) expr 0 where
  usage i _ := i.val + 1
  spectra _ _ := 1
  usage_nonneg _ _ := by positivity
  spectra_nonneg _ _ := zero_le_one
  spectra_ne_zero _ h := one_ne_zero (congrFun h ())
  error_le := by simp [objective, Matrix.mul_apply, expr_eq]

private def seeds (r : Fin 2) : Bool := decide (r = 1)
private abbrev rows := stacked fun r => (replicate (seeds r)).spectra
private def half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev neighbors : {n : ℕ // 0 < n ∧ n ≤ 2 ∧ n < Fintype.card (Fin 2 × Unit)} :=
  ⟨1, by decide⟩
private abbrev keep (τ : ℝ) := retained rows
  ⟨neighbors.val, neighbors.property.1, neighbors.property.2.2⟩ (Set.Iio τ)

private theorem density_zero (p : Fin 2 × Unit) :
    localDensity rows ⟨neighbors.val, neighbors.property.1, neighbors.property.2.2⟩ p = 0 := by
  classical
  have hu : (Finset.univ : Finset (Fin 2 × Unit)) = {(0, ()), (1, ())} := by decide
  obtain ⟨r, ⟨⟩⟩ := p
  fin_cases r <;> norm_num [localDensity, hu, Finset.erase_insert, neighbors,
    rows, stacked, replicate, Multiset.sort_cons]

private theorem mem_keep (τ : ℝ) (p : Fin 2 × Unit) : p ∈ keep τ ↔ 0 < τ := by
  classical
  simp only [keep, retained, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iio]
  rw [density_zero p]

example : keep 0 = ∅ := by
  ext p
  simp [mem_keep]

private theorem keep_one : keep 1 = Finset.univ := by
  ext p
  simp [mem_keep]

private def cluster (s : Finset (Fin 2 × Unit)) (hs : s.Nonempty) :
    CentroidPartition rows s Unit where
  label _ := ()
  onto _ := ⟨⟨hs.choose, hs.choose_spec⟩, rfl⟩
  center _ := centroid (fun p : ↥s => rows p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem median_one (s : Finset (Fin 2 × Unit)) (hs : s.Nonempty) (h : s = Finset.univ)
    (k j : Unit) : consensus (cluster s hs) k j = 1 := by
  subst s
  classical
  have hc : (Finset.univ : Finset (Fin 2 × Unit)).val.attach.card = 2 := by
    rw [Multiset.card_attach, Finset.card_val]
    decide
  simp [consensus, cluster, rows, stacked, replicate, NormedSpace.normalize, EuclideanSpace.norm_eq,
    Multiset.midpointMedian_eq_sorted, hc, Multiset.replicate_succ, Multiset.sort_cons]

private abbrev filtered := cluster (keep 1) (keep_one ▸ Finset.univ_nonempty)
private abbrev unfiltered := cluster Finset.univ Finset.univ_nonempty

private theorem program_one (k j : Unit) : programs filtered k j = 1 := by
  simp [programs, normalizeWeightsOrZero_eq_div, filtered, median_one _ _ keep_one]

-- The second gene never entered a replicate, yet its fitted TPM is fixed by all three cells.
example : ∃ U G,
    IsConsensusNMF counts genes (fun r => replicate (seeds r)) neighbors 1 filtered U G ∧
    (∀ i : Fin 3, 0 < U i () ∧ normalizeWeightsOrZero (U i) () = 1) ∧ G true () = 750000 := by
  have overlap (i : Fin 3) : ∃ k, 0 < ∑ j, expr i j * programs filtered k j := by
    refine ⟨(), ?_⟩
    simp only [expr_eq, program_one, mul_one, Fintype.sum_unique]
    positivity
  obtain ⟨_, fits⟩ := exists_normalizedFit (L := 1) counts genes seeds replicate half
    (by decide) (by norm_num [half]) (by decide) 1
  obtain ⟨_, U, G, hfit, hrows⟩ := fits filtered
    (fun k => by simp [filtered, median_one _ _ keep_one]) overlap
  have hu (i : Fin 3) : normalizeWeightsOrZero (U i) () = 1 := by simpa using (hrows i).2.2.2
  refine ⟨U, G, hfit, fun i => ⟨by simpa using (hrows i).2.1, hu i⟩, ?_⟩
  have htpm (i : Fin 3) : tpm (fun i m => (counts i m : ℝ)) i true = 750000 := by
    fin_cases i <;> norm_num [tpm, normalizeWeightsOrZero_eq_div, counts, Fintype.sum_bool]
  have h := isMinOn_iff.mp (hfit.2.2 true).2 (fun _ => 750000) (fun _ => by norm_num)
  norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, hu, htpm, Fin.sum_univ_three] at h
  have hz : ((750000 : ℝ) - G true ()) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  linarith [sq_eq_zero_iff.mp hz]

private abbrev diagnosticPartition :=
  (⟨unfiltered, fun k => by simp [unfiltered, median_one _ _ rfl]⟩ :
    {B : CentroidPartition rows Finset.univ Unit // ∀ k, 0 < ∑ j, consensus B k j})

example : ∃ fit, rankDiagnostics (fun r => replicate (seeds r)) diagnosticPartition fit =
    (none, 0) := by
  obtain ⟨fit, hsil, herr⟩ :=
    exists_rankAssessment (fun r => replicate (seeds r)) diagnosticPartition
  refine ⟨fit, Prod.ext ?_ ?_⟩
  · rw [hsil]
    change meanSilhouette rows (fun _ => ()) = none
    simp [meanSilhouette, Finset.image_const]
  · have h := herr (fun i _ => (i.val : ℝ) + 1) (fun _ _ => by positivity)
    have hp (k j : Unit) : programs unfiltered k j = 1 := by
      simp [programs, normalizeWeightsOrZero_eq_div, unfiltered, median_one _ _ rfl]
    have hle : (rankDiagnostics (fun r => replicate (seeds r)) diagnosticPartition fit).2 ≤ 0 := by
      simpa [objective, Matrix.mul_apply, diagnosticPartition, expr_eq, hp] using h
    exact le_antisymm hle (Real.sqrt_nonneg _)

-- With no cell–program overlap, zero can be a minimizer and cannot be normalized to unit mass.
example : IsMinOn (residual (programs filtered) (fun _ => 0)) (Set.Ici 0) 0 ∧
    (∑ k : Unit, normalizeWeightsOrZero (0 : Unit → ℝ) k) = 0 := by
  refine ⟨fun v _ => ?_, by simp [normalizeWeightsOrZero_eq_div]⟩
  simp [Domains.Biology.Omics.ConsensusNMF.residual, recon, program_one, sq_nonneg]

-- One cell can use two distinct programs at once. With one marker gene per program,
-- the exact fit of expression (1,3) has fractions (1/4,3/4), not a hard cluster label.
example :
    let P (k j : Bool) : ℝ := if k = j then 1 else 0
    let x (j : Bool) : ℝ := if j then 3 else 1
    IsMinOn (residual P x) (Set.Ici 0) x ∧
      normalizeWeightsOrZero x false = 1 / 4 ∧ normalizeWeightsOrZero x true = 3 / 4 := by
  dsimp only
  refine ⟨fun v _ => ?_, ?_, ?_⟩
  · norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, Fintype.sum_bool]
    positivity
  · norm_num [normalizeWeightsOrZero_eq_div, Fintype.sum_bool]
  · norm_num [normalizeWeightsOrZero_eq_div, Fintype.sum_bool]

end DomainsTest.Biology.Bioinformatics.ConsensusNMFPrograms
