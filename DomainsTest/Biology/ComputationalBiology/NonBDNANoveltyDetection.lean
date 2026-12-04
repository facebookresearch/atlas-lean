/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.NonBDNANoveltyDetection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for discriminative reconstruction in non-B DNA novelty detection

A law on four windows with counting measure and joint weights `26 p(x, y, s)` given by
`(p(x,0,0), p(x,0,1), p(x,1,0), p(x,1,1)) = (6, 0, 0, 1), (1, 0, 1, 5), (1, 4, 0, 1), (2, 0, 2, 2)`
is a non-vacuity witness of `WindowLaw`. It has `p(0, 0) = 5/13`, `p(0, 1) = 2/13`,
`p(1, 0) = 3/26`, `p(1, 1) = 9/26` and `p(s = 1) = 1/2`, and with weight `ω = 13/20` the
threshold `c = 1/2`. Evaluated by unfolding: the label probabilities, the joint and conditional
densities, the motif rule `(0, 1, 1, 0)`, the structure rule `(0, 1, 0, 1)`, both rules at a tie,
and with margin `δ = 2` the population loss `7/10` of the motif rule and `6/5` of the structure
rule. The theorems then give `7/10` as the minimum, pin down every nonnegative score of loss at
most `7/10`, compare the rules at the windows where `(1 + c) p(x, 0, 1) < p(x, y = 0) / 2`, and
the third window shows that without this hypothesis the motif rule can flag a window that the
structure rule does not. The empirical side is evaluated on real windows: the reconstruction
score and the loss of Eq. (2) with an asymmetric loss `d`, a non-identity encoder, unequal
sample sizes and a negative regularization coefficient, the two empirical p-values of a
non-monotone statistic (with ties), and the Benjamini–Hochberg calls.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk
open MathlibExt.Probability.Statistics.MultipleTesting
open Domains.Biology.ComputationalBiology.NonBDNANoveltyDetection

namespace DomainsTest.Biology.ComputationalBiology.NonBDNANoveltyDetection

/-- **Four-window joint weights.** `tbl x y s = 26 p(x, y, s)` for the test law on `Fin 4`.

Source: a non-vacuity witness for the joint law `p(x, y, s)` of M. Hosseini, A. Palmer,
W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep
statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA
structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220,
Section 3. -/
def tbl : Fin 4 → Fin 2 → Fin 2 → ℝ :=
  ![![![6, 0], ![0, 1]], ![![1, 0], ![1, 5]], ![![1, 4], ![0, 1]], ![![2, 0], ![2, 2]]]

/-- **Four-window test law.** Counting measure on `Fin 4` and joint density `tbl x y s / 26`.

Source: a non-vacuity witness for the joint law `p(x, y, s)` of M. Hosseini, A. Palmer,
W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep
statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA
structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220,
Section 3. -/
noncomputable def law : WindowLaw (Fin 4) where
  ref := Measure.count
  dens x y s := tbl x y s / 26
  dens_nonneg x y s := by
    fin_cases x <;> fin_cases y <;> fin_cases s <;> norm_num [tbl]
  measurable_dens _ _ := measurable_of_finite _
  integrable_dens _ _ := Integrable.of_finite
  total := by
    simp only [integral_count, Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num [tbl]

/-- A density of total mass `1/2` is not a `WindowLaw`. -/
example : ¬ ∃ P : WindowLaw (Fin 1), P.ref = Measure.count ∧ ∀ x y s, P.dens x y s = 1 / 8 := by
  rintro ⟨P, hr, hd⟩
  have h := P.total
  rw [hr] at h
  simp only [integral_count, Fin.sum_univ_two, Fin.sum_univ_one, hd] at h
  norm_num at h

private theorem law_dens (x : Fin 4) (y s : Fin 2) : law.dens x y s = tbl x y s / 26 := rfl

private theorem law_ref : law.ref = Measure.count := rfl

private theorem labelProb_zero_zero : law.labelProb 0 0 = 5 / 13 := by
  unfold WindowLaw.labelProb
  rw [law_ref]
  simp only [integral_count, Fin.sum_univ_four, law_dens]
  norm_num [tbl]

private theorem motifProb_law : law.motifProb = 1 / 2 := by
  unfold WindowLaw.motifProb WindowLaw.motifDens
  rw [law_ref]
  simp only [integral_count, Fin.sum_univ_four, law_dens]
  norm_num [tbl]

private theorem threshold_law : law.threshold (13 / 20) = 1 / 2 := by
  unfold WindowLaw.threshold
  rw [labelProb_zero_zero, motifProb_law]
  norm_num

private theorem motifRule_law : law.motifRule (13 / 20) = ![0, 1, 1, 0] := by
  funext x
  unfold WindowLaw.motifRule WindowLaw.motifDens
  rw [threshold_law]
  fin_cases x <;> norm_num [law_dens, tbl]

private theorem bDNADens_law : law.bDNADens = ![3 / 5, 1 / 10, 1 / 10, 1 / 5] := by
  funext x
  unfold WindowLaw.bDNADens
  rw [labelProb_zero_zero]
  fin_cases x <;> norm_num [law_dens, tbl]

private theorem motifWindowDens_law :
    law.motifWindowDens = ![1 / 13, 5 / 13, 5 / 13, 2 / 13] := by
  funext x
  unfold WindowLaw.motifWindowDens WindowLaw.motifDens
  rw [motifProb_law]
  fin_cases x <;> norm_num [law_dens, tbl]

private theorem populationLoss_motifRule_law :
    law.populationLoss (13 / 20) 2 (law.motifRule (13 / 20)) = 7 / 10 := by
  unfold WindowLaw.populationLoss hingeRisk
  rw [motifRule_law, bDNADens_law, motifWindowDens_law, law_ref]
  simp only [integral_count, Fin.sum_univ_four]
  norm_num [max_def]

/-- `p(y = 0, s = 0) = 10/26 = 5/13`. -/
example : law.labelProb 0 0 = 5 / 13 := labelProb_zero_zero

/-- The off-diagonal label probabilities differ: `p(0, 1) = 4/26`, `p(1, 0) = 3/26`, and
`p(1, 1) = 9/26`. -/
example : law.labelProb 0 1 = 2 / 13 ∧ law.labelProb 1 0 = 3 / 26 ∧
    law.labelProb 1 1 = 9 / 26 := by
  unfold WindowLaw.labelProb
  rw [law_ref]
  simp only [integral_count, Fin.sum_univ_four, law_dens]
  norm_num [tbl]

/-- `p(s = 1) = 13/26 = 1/2`, the sum `2/13 + 9/26` over structure labels. -/
example : law.motifProb = 1 / 2 ∧ law.motifProb = law.labelProb 0 1 + law.labelProb 1 1 :=
  ⟨motifProb_law, law.motifProb_eq_add⟩

/-- The joint densities `p(x, s = 1)` at the second window, `p(x, y = 0)` at the third and
`p(x, y = 1)` at the fourth: `5/26`, `5/26` and `4/26`. -/
example : law.motifDens 1 = 5 / 26 ∧ law.structDens 0 2 = 5 / 26 ∧
    law.structDens 1 3 = 2 / 13 := by
  unfold WindowLaw.motifDens WindowLaw.structDens
  norm_num [law_dens, tbl]

/-- With `ω = 13/20`, `c = (13/20) (5/13) / (1/2) = 1/2`, not `ω`. -/
example : law.threshold (13 / 20) = 1 / 2 ∧ law.threshold (13 / 20) ≠ 13 / 20 := by
  rw [threshold_law]
  norm_num

/-- The B-DNA density `p(x | y = 0, s = 0) = 26 p(x, 0, 0) / 10` and the motif-window density
`p(x | s = 1) = 26 p(x, s = 1) / 13`. -/
example : law.bDNADens 0 = 3 / 5 ∧ law.motifWindowDens 1 = 5 / 13 := by
  rw [bDNADens_law, motifWindowDens_law]
  norm_num

/-- The motif rule by unfolding: `c p(x, s = 1)` against `p(x, 0, 0)` is `1/2` vs `6`, `5/2`
vs `1`, `5/2` vs `1` and `1` vs `2` (in units of `1/26`). -/
example : law.motifRule (13 / 20) 0 = 0 ∧ law.motifRule (13 / 20) 1 = 1 ∧
    law.motifRule (13 / 20) 2 = 1 ∧ law.motifRule (13 / 20) 3 = 0 := by
  rw [motifRule_law]
  norm_num

/-- A tie: with `ω = 13/10`, `c = 1` and `c p(x, s = 1) = 2 = p(x, 0, 0)` at the fourth window,
where the motif rule is `0`. -/
example : law.threshold (13 / 10) = 1 ∧ law.motifRule (13 / 10) 3 = 0 := by
  have hc : law.threshold (13 / 10) = 1 := by
    unfold WindowLaw.threshold
    rw [labelProb_zero_zero, motifProb_law]
    norm_num
  refine ⟨hc, ?_⟩
  unfold WindowLaw.motifRule WindowLaw.motifDens
  rw [hc]
  norm_num [law_dens, tbl]

/-- The structure rule by unfolding: `2 c p(x, y = 1)` against `p(x, y = 0)` is `1` vs `6`,
`6` vs `1`, `1` vs `5` and `4` vs `2` (in units of `1/26`). -/
example : law.structureRule (13 / 20) 0 = 0 ∧ law.structureRule (13 / 20) 1 = 1 ∧
    law.structureRule (13 / 20) 2 = 0 ∧ law.structureRule (13 / 20) 3 = 1 := by
  unfold WindowLaw.structureRule WindowLaw.structDens
  rw [threshold_law]
  norm_num [law_dens, tbl]

/-- A tie: with `ω = 39/10`, `c = 3` and `2 c p(x, y = 1) = 6 = p(x, y = 0)` at the first window,
where the structure rule is `0`. -/
example : law.structureRule (39 / 10) 0 = 0 := by
  have hc : law.threshold (39 / 10) = 3 := by
    unfold WindowLaw.threshold
    rw [labelProb_zero_zero, motifProb_law]
    norm_num
  unfold WindowLaw.structureRule WindowLaw.structDens
  rw [hc]
  norm_num [law_dens, tbl]

/-- The motif rule is the likelihood-ratio rule at the second window:
`1/10 < (13/20) (5/13)`. -/
example : likelihoodRatioRule law.bDNADens law.motifWindowDens (13 / 20) 1 = 1 := by
  unfold likelihoodRatioRule
  rw [bDNADens_law, motifWindowDens_law]
  norm_num

/-- The population loss of the motif rule by unfolding, with `δ = 2`: `2 (1/10 + 1/10)` and
`(13/20) · 2 (1/13 + 2/13)`, so `2/5 + 3/10 = 7/10`. -/
example : law.populationLoss (13 / 20) 2 (law.motifRule (13 / 20)) = 7 / 10 :=
  populationLoss_motifRule_law

/-- The structure rule used as a score has population loss `3/5 + 3/5 = 6/5`, not `7/10`. -/
example : law.populationLoss (13 / 20) 2 ![0, 1, 0, 1] = 6 / 5 ∧
    law.populationLoss (13 / 20) 2 ![0, 1, 0, 1] ≠ 7 / 10 := by
  unfold WindowLaw.populationLoss hingeRisk
  rw [bDNADens_law, motifWindowDens_law, law_ref]
  simp only [integral_count, Fin.sum_univ_four]
  norm_num [max_def]

/-- Every nonnegative score has population loss at least `7/10`. -/
example (K : Fin 4 → ℝ) (hK : ∀ x, 0 ≤ K x) : 7 / 10 ≤ law.populationLoss (13 / 20) 2 K := by
  have h := law.populationLoss_motifRule_le (ω := 13 / 20) (by norm_num : (0 : ℝ) ≤ 2)
    (by rw [labelProb_zero_zero]; norm_num) (measurable_of_finite K).aemeasurable
    (ae_of_all _ hK) (by rw [law_ref]; exact Integrable.of_finite)
  rw [populationLoss_motifRule_law] at h
  exact h

/-- A nonnegative score of population loss at most `7/10` is `0` at the first and fourth windows
and at least `1` at the second and third. -/
example (K : Fin 4 → ℝ) (hK : ∀ x, 0 ≤ K x)
    (hle : law.populationLoss (13 / 20) 2 K ≤ 7 / 10) :
    K 0 = 0 ∧ 1 ≤ K 1 ∧ 1 ≤ K 2 ∧ K 3 = 0 := by
  have h := law.ae_min_one_eq_motifRule (ω := 13 / 20) (δ := 2) (by norm_num)
    (by rw [labelProb_zero_zero]; norm_num) (measurable_of_finite K).aemeasurable
    (ae_of_all _ hK) (by rw [law_ref]; exact Integrable.of_finite)
    (hle.trans populationLoss_motifRule_law.ge)
  rw [law_ref, Measure.ae_count_iff] at h
  have ht : ∀ x, law.threshold (13 / 20) * law.motifDens x ≠ law.dens x 0 0 := by
    intro x
    unfold WindowLaw.motifDens
    rw [threshold_law]
    fin_cases x <;> norm_num [law_dens, tbl]
  have h0 := h 0 (ht 0)
  have h1 := h 1 (ht 1)
  have h2 := h 2 (ht 2)
  have h3 := h 3 (ht 3)
  rw [motifRule_law] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  refine ⟨?_, h1, h2, ?_⟩
  · rcases min_choice (K 0) 1 with h' | h' <;> rw [h'] at h0
    · exact h0
    · norm_num at h0
  · rcases min_choice (K 3) 1 with h' | h' <;> rw [h'] at h3
    · exact h3
    · norm_num at h3

/-- At the second and fourth windows the hypothesis `(1 + c) p(x, 0, 1) < p(x, y = 0) / 2`
holds (`0 < 1/2` and `0 < 1`, in units of `1/26`), so the motif rule is below the structure
rule there. -/
example : law.motifRule (13 / 20) 1 ≤ law.structureRule (13 / 20) 1 ∧
    law.motifRule (13 / 20) 3 ≤ law.structureRule (13 / 20) 3 := by
  have hyp : ∀ x : Fin 4, x = 1 ∨ x = 3 →
      (1 + law.threshold (13 / 20)) * law.dens x 0 1 < 1 / 2 * law.structDens 0 x := by
    intro x hx
    unfold WindowLaw.structDens
    rw [threshold_law]
    rcases hx with rfl | rfl <;> norm_num [law_dens, tbl]
  exact ⟨law.motifRule_le_structureRule (by norm_num) 1 (hyp 1 (Or.inl rfl)),
    law.motifRule_le_structureRule (by norm_num) 3 (hyp 3 (Or.inr rfl))⟩

/-- The structure rule flags the fourth window, which the motif rule does not. -/
example : law.motifRule (13 / 20) 3 < law.structureRule (13 / 20) 3 := by
  rw [motifRule_law]
  unfold WindowLaw.structureRule WindowLaw.structDens
  rw [threshold_law]
  norm_num [law_dens, tbl]

/-- At the third window the hypothesis fails (`(3/2) · 4 = 6 ≥ 5/2`) and the motif rule flags a
window that the structure rule does not. -/
example : ¬ (1 + law.threshold (13 / 20)) * law.dens 2 0 1 < 1 / 2 * law.structDens 0 2 ∧
    law.structureRule (13 / 20) 2 < law.motifRule (13 / 20) 2 := by
  rw [motifRule_law]
  unfold WindowLaw.structureRule WindowLaw.structDens
  rw [threshold_law]
  norm_num [law_dens, tbl]

/-- The reconstruction score with the asymmetric loss `d x y = 2 x - y`, the encoder `x ↦ 2 x`,
the decoder `z ↦ z / 4` and `δ = 4`: `4⁻¹ (2 · 2 - 1) = 3/4`; swapping the arguments of `d`
would give `0`, and dropping `δ⁻¹` would give `3`. -/
example : reconstructionScore (fun x y : ℝ => 2 * x - y) (fun x => 2 * x) (fun z => z / 4) 4 2
    = 3 / 4 := by
  unfold reconstructionScore
  norm_num

/-- The population loss at the reconstruction score is the expected loss of the first two terms
of Eq. (2). -/
example (d : Fin 4 → Fin 4 → ℝ) (F G : Fin 4 → Fin 4) :
    law.populationLoss (13 / 20) 2 (reconstructionScore d F G 2) =
      (∫ x, d x (G (F x)) * law.bDNADens x ∂law.ref)
        + 13 / 20 * ∫ x, max 0 (2 - d x (G (F x))) * law.motifWindowDens x ∂law.ref :=
  law.populationLoss_reconstructionScore d F G (by norm_num)

/-- The loss of Eq. (2) with `d x y = 2 x - y`, the encoder `x ↦ 2 x`, the decoder `z ↦ z / 4`,
`ω = 3`, `δ = 5`, `r = -1/4`, `T v = v 0 + v 1`, B-DNA windows `(2, 4)` and motif windows
`(2, 8, 3)`: the reconstruction errors are `3, 6` and `3, 12, 9/2`, so the loss is
`(1/2)(3 + 6) + (3/3)(2 + 0 + 1/2) - (1/4)(4 + 8) = 9/2 + 5/2 - 3 = 4`. -/
example : discriminativeLoss (fun x y : ℝ => 2 * x - y) (fun x => 2 * x) (fun z => z / 4) 3 5
    (-1 / 4) (fun v => v 0 + v 1) ![2, 4] ![2, 8, 3] = 4 := by
  unfold discriminativeLoss
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num [max_def]

/-- The lower-tail p-value of the statistic `S x = (x - 4) ^ 2` against held-out windows
`(1, 3, 5, 7)`, whose statistics are `(9, 1, 1, 9)`: at `5` (statistic `1`, two ties) it is
`2/4`, and at `7` (statistic `9`) it is `4/4`. -/
example : lowerTailPValue (fun x : ℝ => (x - 4) ^ 2) ![1, 3, 5, 7] 5 = 1 / 2 ∧
    lowerTailPValue (fun x : ℝ => (x - 4) ^ 2) ![1, 3, 5, 7] 7 = 1 := by
  unfold lowerTailPValue ProbabilityTheory.empCDF
  simp only [Finset.card_filter, Fin.sum_univ_four]
  norm_num

/-- The upper-tail p-value at `5` is `1 - 1/2`, the fraction `2/4` of held-out statistics above
`1`. -/
example : upperTailPValue (fun x : ℝ => (x - 4) ^ 2) ![1, 3, 5, 7] 5 = 1 / 2 := by
  rw [upperTailPValue_eq (by norm_num)]
  simp only [Finset.card_filter, Fin.sum_univ_four]
  norm_num

/-- The upper-tail p-value at `7` (statistic `9`, the largest held-out statistic) is `1 - 4/4 = 0`,
by unfolding. -/
example : upperTailPValue (fun x : ℝ => (x - 4) ^ 2) ![1, 3, 5, 7] 7 = 0 := by
  unfold upperTailPValue lowerTailPValue ProbabilityTheory.empCDF
  simp only [Finset.card_filter, Fin.sum_univ_four]
  norm_num

/-- Benjamini–Hochberg at level `1/2` on the lower-tail p-values `(0, 1)` of the motif windows
`0` and `8` against held-out windows `(1, 3, 5, 7)` calls the first window only. -/
example : structureCalls (1 / 2) (lowerTailPValue id ![(1 : ℝ), 3, 5, 7]) ![0, 8] = {0} := by
  have hl0 : lowerTailPValue id ![(1 : ℝ), 3, 5, 7] 0 = 0 := by
    unfold lowerTailPValue ProbabilityTheory.empCDF
    simp only [Finset.card_filter, Fin.sum_univ_four]
    norm_num
  have hl8 : lowerTailPValue id ![(1 : ℝ), 3, 5, 7] 8 = 1 := by
    unfold lowerTailPValue ProbabilityTheory.empCDF
    simp only [Finset.card_filter, Fin.sum_univ_four]
    norm_num
  have hp : (fun i => lowerTailPValue id ![(1 : ℝ), 3, 5, 7] (![(0 : ℝ), 8] i)) = ![0, 1] := by
    funext i
    fin_cases i <;> simp [hl0, hl8]
  have hnum : ∀ t : ℝ, 0 ≤ t → t < 1 → numBelow ![(0 : ℝ), 1] t = 1 := by
    intro t ht0 ht1
    unfold numBelow
    rw [show (Finset.univ.filter fun i : Fin 2 => ![(0 : ℝ), 1] i ≤ t) = {0} by
      ext i
      fin_cases i <;> simp [ht0, not_le.2 ht1]]
    rfl
  have hidx : bhIndex (1 / 2) ![(0 : ℝ), 1] = 1 := by
    apply le_antisymm
    · by_contra hlt
      have h2 : bhIndex (1 / 2) ![(0 : ℝ), 1] = 2 := by
        have := bhIndex_le (1 / 2) ![(0 : ℝ), 1]
        omega
      have := bhIndex_le_numBelow (1 / 2) ![(0 : ℝ), 1]
      rw [h2, hnum _ (by norm_num) (by norm_num)] at this
      omega
    · exact le_bhIndex (by norm_num) (by rw [hnum _ (by norm_num) (by norm_num)])
  unfold structureCalls bhRejections
  rw [hp, hidx]
  ext i
  fin_cases i <;> norm_num

end DomainsTest.Biology.ComputationalBiology.NonBDNANoveltyDetection
