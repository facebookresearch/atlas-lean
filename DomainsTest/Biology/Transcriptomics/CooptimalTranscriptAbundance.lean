/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.CooptimalTranscriptAbundance

/-!
# Raw abundance ranges with unequal effective lengths

Three distinct source-to-sink paths have two phasing constraints and effective lengths
one, two, and one. Their raw feasible vectors are `(1/2 - q, q, 1/2 - q)` for
`0 ≤ q ≤ 1/2`. Tests apply the range theorem to normalization, a nonempty likelihood
sample, compactness, convexity, attained endpoints, and intermediate co-optimal values.

H. Zheng, C. Ma and C. Kingsford, "Deriving ranges of optimal estimated transcript
expression due to nonidentifiability", Journal of Computational Biology 29(2) (2022), 121–139,
Sections 2.1, 2.2 and 2.5, https://doi.org/10.1089/cmb.2021.0444;
C. Ma, H. Zheng and C. Kingsford, "Exact transcript quantification over splice graphs",
Algorithms for Molecular Biology 16:5 (2021), Methods, "Reparameterization", Lemma 2,
Equation (1) and Theorem 1, https://doi.org/10.1186/s13015-021-00184-7.
-/

namespace DomainsTest.Biology.CooptimalTranscriptAbundance

open Domains.Biology.Transcriptomics.ReferenceAbundanceFiber
open WantedExt.Biology.CooptimalTranscriptAbundanceWanted
open MathlibExt.Combinatorics.Graph.ArcNetwork Convexity Matrix Set

private def panel : Panel (Fin 6) (Fin 7) (Fin 3) (Fin 2) where
  tail := ![0, 1, 2, 4, 1, 3, 2]
  head := ![1, 2, 4, 5, 3, 4, 5]
  start := 0
  finish := 5
  endpoints_ne := by decide
  source := by decide
  sink := by decide
  forward := ⟨Fin.val, by decide⟩
  path := ![[0, 1, 6], [0, 1, 2, 3], [0, 4, 5, 3]]
  valid j := by fin_cases j <;> simp [IsArcWalk, List.isChain_cons_cons]
  distinct := by decide +kernel
  pattern := ![[1], [3]]
  phasing i := by
    fin_cases i
    · exact ⟨by decide, 1, 2, by simp [IsArcWalk]⟩
    · exact ⟨by decide, 4, 5, by simp [IsArcWalk]⟩

private theorem entries : incidence panel = !![1, 1, 0; 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def affinity : Affinity (Fin 2) (Fin 3) where
  mass := incidence panel
  nonneg z j := by rw [entries]; fin_cases z <;> fin_cases j <;> norm_num
  column_pos j := by
    rw [Fin.sum_univ_two, entries]
    fin_cases j <;> norm_num

private noncomputable def anchor : StdSimplex ℝ (Fin 3) :=
  .duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def raw (q : ℝ) : Fin 3 → ℝ := ![1 / 2 - q, q, 1 / 2 - q]

private theorem feasible (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
    raw q ∈ rawFiber panel ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ)) := by
  constructor
  · intro j
    fin_cases j
    · change 0 ≤ 1 / 2 - q
      exact sub_nonneg.mpr hq.2
    · exact hq.1
    · change 0 ≤ 1 / 2 - q
      exact sub_nonneg.mpr hq.2
  · rw [entries]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, raw, anchor,
      Finsupp.single_apply]

private theorem anchor_likelihood : affinity.copyLikelihood [0, 1] anchor = 1 / 4 := by
  change (affinity.copyLaw anchor 0).toReal * ((affinity.copyLaw anchor 1).toReal * 1) = _
  norm_num [Affinity.copyLaw_mass, Affinity.totalMass_eq_sum, affinity, entries,
    mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, anchor, Finsupp.single_apply]

private theorem anchor_optimal : IsMaxOn (affinity.copyLikelihood [0, 1]) univ anchor := by
  apply isMaxOn_iff.mpr
  intro σ _
  have hs := (affinity.copyLaw σ).tsum_coe
  rw [tsum_fintype, Fin.sum_univ_two] at hs
  have hr : (affinity.copyLaw σ 0).toReal + (affinity.copyLaw σ 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hs]
    exact ENNReal.toReal_one
  change (affinity.copyLaw σ 0).toReal * ((affinity.copyLaw σ 1).toReal * 1) ≤ _
  rw [mul_one, anchor_likelihood]
  nlinarith [sq_nonneg ((affinity.copyLaw σ 0).toReal - (affinity.copyLaw σ 1).toReal)]

example : ∀ q ∈ Icc (0 : ℝ) (1 / 2), ∃ s > (0 : ℝ), ∃ σ : StdSimplex ℝ (Fin 3),
    s = 1 - q ∧ raw q = s • (σ.weights : Fin 3 → ℝ) ∧
      affinity.copyLaw σ = affinity.copyLaw anchor := by
  intro q hq
  obtain ⟨s, hs, σ, he, hlaw⟩ :=
    (linearProgrammingRange_of_equal_phasing_totals panel affinity id (fun _ ↦ 1)
      Function.surjective_id (by intro z j; simp [affinity]) anchor 1 (by norm_num) [0, 1]).1
        (raw q) (feasible q hq)
  have hsum := congrArg (fun d : Fin 3 → ℝ ↦ ∑ j, d j) he
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, σ.total_of_fintype, mul_one] at hsum
  rw [Fin.sum_univ_three] at hsum
  norm_num [raw] at hsum
  refine ⟨s, hs, σ, ?_, he, hlaw⟩
  linarith

example : IsMaxOn (affinity.copyLikelihood [0, 1]) univ (.single 1) := by
  apply (linearProgrammingRange_of_equal_phasing_totals panel affinity id (fun _ ↦ 1)
    Function.surjective_id (by intro z j; simp [affinity]) anchor 1 (by norm_num) [0, 1]).2.1
      anchor_optimal (.single 1) (1 / 2) (by norm_num)
  have he : (1 / 2 : ℝ) • ((StdSimplex.single 1).weights : Fin 3 → ℝ) = raw (1 / 2) := by
    ext j
    fin_cases j <;> norm_num [raw, Finsupp.single_apply]
  rw [he]
  exact feasible (1 / 2) (by norm_num)

example : IsCompact (rawFiber panel ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ))) ∧
    Convex ℝ (rawFiber panel ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ))) := by
  have h := linearProgrammingRange_of_equal_phasing_totals panel affinity id (fun _ ↦ 1)
    Function.surjective_id (by intro z j; simp [affinity]) anchor 1 (by norm_num) [0, 1]
  exact ⟨h.2.2.1, h.2.2.2.1⟩

example : (fun d : Fin 3 → ℝ ↦ d 1) '' rawFiber panel
    ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ)) = Icc (0 : ℝ) (1 / 2) := by
  have h := linearProgrammingRange_of_equal_phasing_totals panel affinity id (fun _ ↦ 1)
    Function.surjective_id (by intro z j; simp [affinity]) anchor 1 (by norm_num) [0, 1]
  obtain ⟨x, hx, y, hy, hlo, hhi, _, hrange⟩ := h.2.2.2.2 1
  have hbounds : ∀ d ∈ rawFiber panel ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ)),
      d 1 ∈ Icc (0 : ℝ) (1 / 2) := by
    intro d hd
    refine ⟨hd.1 1, ?_⟩
    have he := congrFun hd.2 0
    rw [entries] at he
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, anchor, Finsupp.single_apply] at he
    linarith [hd.1 0]
  have hxj : x 1 = 0 := by
    have hl := isMinOn_iff.mp hlo (raw 0) (feasible 0 (by norm_num))
    norm_num [raw] at hl
    linarith [(hbounds x hx).1]
  have hyj : y 1 = 1 / 2 := by
    have hh := isMaxOn_iff.mp hhi (raw (1 / 2)) (feasible (1 / 2) (by norm_num))
    norm_num [raw] at hh
    linarith [(hbounds y hy).2]
  simpa only [hxj, hyj] using hrange

example : ∃ d ∈ rawFiber panel ((1 : ℝ) • (anchor.weights : Fin 3 → ℝ)),
    d 1 = 1 / 4 ∧ ∃ s > (0 : ℝ), ∃ σ : StdSimplex ℝ (Fin 3),
      d = s • (σ.weights : Fin 3 → ℝ) ∧
      affinity.copyLaw σ = affinity.copyLaw anchor ∧
      IsMaxOn (affinity.copyLikelihood [0, 1]) univ σ := by
  have h := linearProgrammingRange_of_equal_phasing_totals panel affinity id (fun _ ↦ 1)
    Function.surjective_id (by intro z j; simp [affinity]) anchor 1 (by norm_num) [0, 1]
  have hd := feasible (1 / 4) (by norm_num)
  obtain ⟨s, hs, σ, he, hlaw⟩ := h.1 (raw (1 / 4)) hd
  refine ⟨raw (1 / 4), hd, by norm_num [raw], s, hs, σ, he, hlaw, ?_⟩
  exact h.2.1 anchor_optimal σ s hs (he ▸ hd)

example : (∑ j, raw 0 j) = 1 ∧ (∑ j, raw (1 / 2) j) = 1 / 2 ∧
    (∀ j, affinity.length j = (![1, 2, 1] : Fin 3 → ℝ) j) := by
  constructor
  · norm_num [Fin.sum_univ_three, raw]
  constructor
  · norm_num [Fin.sum_univ_three, raw]
  · intro j
    change ∑ z, incidence panel z j = _
    rw [entries, Fin.sum_univ_two]
    fin_cases j <;> norm_num

end DomainsTest.Biology.CooptimalTranscriptAbundance
