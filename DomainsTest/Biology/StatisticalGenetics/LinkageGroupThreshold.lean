/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.LinkageGroupThreshold
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the linkage-group threshold

An eight-individual Bernoulli-half population exercises the binomial law and both tails at
threshold two. A four-marker realization exercises retained clusters and an edge exactly at
that threshold, and derives connectivity conclusions for every minimum spanning tree.

Source: Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, "Efficient and accurate construction of
genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008),
e1000212, Materials and Methods (clustering markers into linkage groups) and Supplementary
Text S1, Theorem 1, https://doi.org/10.1371/journal.pgen.1000212.
-/

namespace DomainsTest.Biology.LinkageGroupThreshold

open MeasureTheory ProbabilityTheory WantedExt.Biology.LinkageGroupThresholdWanted
open scoped BigOperators

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

private noncomputable def population : Measure (Fin 8 → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false half

private instance : IsProbabilityMeasure population := by
  unfold population
  infer_instance

private def genotypes (m : Fin 4) (ω : Fin 8 → Bool) (k : Fin 8) : Bool :=
  if m = 0 then false else if m = 1 then ω k else
    if m = 2 then decide (k.val < 3) else decide (k.val < 4)

private lemma indicator_eq (k : Fin 8) (ω : Fin 8 → Bool) :
    recombinantIndicator genotypes 0 1 k ω = if ω k = true then 1 else 0 := by
  cases h : ω k <;> simp [recombinantIndicator, genotypes, h]

private lemma indicators_independent :
    iIndepFun (recombinantIndicator genotypes 0 1) population := by
  have h := iIndepFun_infinitePi (P := fun _ : Fin 8 => bernoulliMeasure true false half)
    (X := fun _ (b : Bool) => if b = true then (1 : ℕ) else 0)
    (fun _ => Measurable.of_discrete)
  convert h using 1
  · ext k ω
    exact indicator_eq k ω
  · rfl

private lemma indicators_bernoulli (k : Fin 8) :
    HasLaw (recombinantIndicator genotypes 0 1 k) (bernoulliMeasure (1 : ℕ) 0 half)
      population := by
  have heval : HasLaw (fun ω : Fin 8 → Bool => ω k) (bernoulliMeasure true false half)
      population := ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hm : HasLaw (fun b : Bool => if b = true then (1 : ℕ) else 0)
      (bernoulliMeasure (1 : ℕ) 0 half) (bernoulliMeasure true false half) := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    simp [map_bernoulliMeasure]
  exact (hm.fun_comp heval).congr (Filter.Eventually.of_forall fun ω => indicator_eq k ω)

private theorem threshold_result :
    HasLaw (fun ω => hammingDist (genotypes 0 ω) (genotypes 1 ω)) (binomial 8 half) population ∧
    population.real {ω | (hammingDist (genotypes 0 ω) (genotypes 1 ω) : ℝ) ≤ 2} ≤
      Real.exp (-2 * ((8 : ℝ) / 2 - 2) ^ 2 / 8) ∧
    (∀ ε : ℝ, 0 < ε → -2 * ((8 : ℝ) / 2 - 2) ^ 2 / 8 = Real.log ε →
      population.real {ω | (hammingDist (genotypes 0 ω) (genotypes 1 ω) : ℝ) < 2} ≤ ε) ∧
    (∀ (ω : Fin 8 → Bool) (T : SimpleGraph (Fin 4)),
      IsMinimumSpanningTree (fun m => genotypes m ω) T → ∀ a b : Fin 4,
      (cutGraph (fun m => genotypes m ω) (⊤ : SimpleGraph (Fin 4)) 2).connectedComponentMk a =
        (cutGraph (fun m => genotypes m ω) (⊤ : SimpleGraph (Fin 4)) 2).connectedComponentMk b ↔
      (cutGraph (fun m => genotypes m ω) T 2).connectedComponentMk a =
        (cutGraph (fun m => genotypes m ω) T 2).connectedComponentMk b) :=
  hoeffding_linkage_threshold population 8 genotypes 0 1 indicators_independent
    indicators_bernoulli 2 (by norm_num) (by norm_num)

example : HasLaw (fun ω => hammingDist (genotypes 0 ω) (genotypes 1 ω))
    (binomial 8 half) population := threshold_result.1

example : population.real {ω | (hammingDist (genotypes 0 ω) (genotypes 1 ω) : ℝ) ≤ 2} ≤
    Real.exp (-1) := by
  convert threshold_result.2.1 using 1
  norm_num

example : population.real {ω | (hammingDist (genotypes 0 ω) (genotypes 1 ω) : ℝ) < 2} ≤
    Real.exp (-1) := by
  exact threshold_result.2.2.1 (Real.exp (-1)) (Real.exp_pos _) (by norm_num)

example : population.real {ω | hammingDist (genotypes 0 ω) (genotypes 1 ω) = 2} =
    7 / 64 := by
  have h := threshold_result.1.measureReal_eq (p := fun k => k = 2) .of_discrete
  rw [h]
  norm_num [binomial_real_singleton, Nat.choose, half]

private def realization (k : Fin 8) : Bool := decide (k.val < 1)

private lemma retained_left :
    (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4)) 2).Adj 0 1 := by
  change (0 : Fin 4) ≠ 1 ∧ (hammingDist (genotypes 0 realization) (genotypes 1 realization) : ℝ) < 2
  have hd : hammingDist (genotypes 0 realization) (genotypes 1 realization) = 1 := by decide
  norm_num [hd]

private lemma retained_right :
    (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4)) 2).Adj 2 3 := by
  change (2 : Fin 4) ≠ 3 ∧ (hammingDist (genotypes 2 realization) (genotypes 3 realization) : ℝ) < 2
  have hd : hammingDist (genotypes 2 realization) (genotypes 3 realization) = 1 := by decide
  norm_num [hd]

example : ¬(cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4)) 2).Adj 1 2 := by
  change ¬((1 : Fin 4) ≠ 2 ∧
    (hammingDist (genotypes 1 realization) (genotypes 2 realization) : ℝ) < 2)
  have hd : hammingDist (genotypes 1 realization) (genotypes 2 realization) = 2 := by decide
  norm_num [hd]

private lemma retained_cluster {a b : Fin 4}
    (h : (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4)) 2).Adj a b) :
    a.val < 2 ↔ b.val < 2 := by
  have htable : ∀ a b : Fin 4,
      hammingDist (genotypes a realization) (genotypes b realization) < 2 →
      (a.val < 2 ↔ b.val < 2) := by decide
  exact htable a b (by exact_mod_cast h.2)

private lemma complete_clusters_separate :
    (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4))
      2).connectedComponentMk 0 ≠
      (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4))
        2).connectedComponentMk 2 := by
  intro heq
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
  have hinvariant : ∀ {a b : Fin 4},
      (cutGraph (fun m => genotypes m realization) (⊤ : SimpleGraph (Fin 4)) 2).Walk a b →
      (a.val < 2 ↔ b.val < 2) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons h q ih => exact (retained_cluster h).trans ih
  have h := hinvariant p
  norm_num at h

private lemma mst_left_cluster (T : SimpleGraph (Fin 4))
    (hT : IsMinimumSpanningTree (fun m => genotypes m realization) T) :
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 0 =
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 1 :=
  (threshold_result.2.2.2 realization T hT 0 1).mp
    (SimpleGraph.ConnectedComponent.eq.mpr retained_left.reachable)

private lemma mst_right_cluster (T : SimpleGraph (Fin 4))
    (hT : IsMinimumSpanningTree (fun m => genotypes m realization) T) :
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 2 =
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 3 :=
  (threshold_result.2.2.2 realization T hT 2 3).mp
    (SimpleGraph.ConnectedComponent.eq.mpr retained_right.reachable)

private lemma mst_clusters_separate (T : SimpleGraph (Fin 4))
    (hT : IsMinimumSpanningTree (fun m => genotypes m realization) T) :
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 0 ≠
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 2 :=
  fun heq => complete_clusters_separate ((threshold_result.2.2.2 realization T hT 0 2).mpr heq)

private lemma fixture_mst_exists :
    ∃ T : SimpleGraph (Fin 4), IsMinimumSpanningTree (fun m => genotypes m realization) T := by
  classical
  let : Fintype (SimpleGraph (Fin 4)) := Fintype.ofFinite _
  let trees : Finset (SimpleGraph (Fin 4)) := Finset.univ.filter (fun T => T.IsTree)
  obtain ⟨T, _, htree⟩ :=
    (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected).exists_isTree_le
  have hne : trees.Nonempty := ⟨T, by simp [trees, htree]⟩
  obtain ⟨S, hS, hmin⟩ :=
    trees.exists_min_image (totalWeight (fun m => genotypes m realization)) hne
  exact ⟨S, (Finset.mem_filter.mp hS).2, fun U hU => hmin U (by simp [trees, hU])⟩

example : ∃ T : SimpleGraph (Fin 4),
    IsMinimumSpanningTree (fun m => genotypes m realization) T ∧
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 0 =
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 1 ∧
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 2 =
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 3 ∧
    (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 0 ≠
      (cutGraph (fun m => genotypes m realization) T 2).connectedComponentMk 2 := by
  obtain ⟨T, hT⟩ := fixture_mst_exists
  exact ⟨T, hT, mst_left_cluster T hT, mst_right_cluster T hT, mst_clusters_separate T hT⟩

end DomainsTest.Biology.LinkageGroupThreshold
