/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph

/-!
# Tests for the fuzzy k-nearest-neighbour graph of spike waveforms

A four-point ultrametric instance with `k = 3`: the points split into two pairs, points in the
same pair at distance `2` and points in different pairs at distance `4`. Every point has a unique
nearest neighbour, so `ρ = 2` everywhere, a single neighbour lies within distance `ρ`, and the
scale equation is solved by the constant scale `σ = 2 / log (2 / (log₂ 3 - 1))`. The test
discharges every hypothesis of `exists_unique_localScale_and_fuzzyGraph` on this instance and
checks each of its conclusions: directed weights in `[0, 1]`, symmetry of the fuzzy graph, and
the weight-`1` edge. It also evaluates the weights directly: `0` off the neighbour sets, `1` at
nearest neighbours, and the interior value `(log₂ 3 - 1) / 2` beyond. Through
`localScale_properties_and_fuzzyGraph_bounds` it checks that this scale is the only positive
solution and that a fuzzy weight dominates both directed weights.

Source: E. K. Lee et al., "Non-linear dimensionality reduction on extracellular waveforms
reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`: Appendix 1, "UMAP dimensionality reduction", "Graph
construction", for `ρᵢ`, `σᵢ`, the weights and `B`; the legend of Figure 2 ("The 1-nearest
neighbors are connected by en edge of weight 1.0", "These edges, a and b, are made symmetric
according to a+b−a⋅b") and, in the Materials and methods, "A step-by-step guide to UMAP and
Louvain clustering in WaveMAP", Figure 2A–ii.b, ii.d and ii.e ("This ensures that every point is
connected to at least one other point", "an asymmetric directed graph with edge weights between
zero and one", "a graph that now has symmetric edge weights") for the weights in `[0, 1]`, the
symmetry of `B` and the weight-`1` edge.
-/

namespace DomainsTest.Biology.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph

open WantedExt.Biology.FuzzyKnnSpikeGraphWanted

/-- Ultrametric on four points: pairs `{0, 1}` and `{2, 3}` at distance `2` within and `4`
across. -/
private def treeDist : Fin 4 → Fin 4 → ℝ := fun i j =>
  if i = j then 0 else if i.val / 2 = j.val / 2 then 2 else 4

/-- The ultrametric as a pseudometric space. -/
private instance treePseudo : PseudoMetricSpace (Fin 4) where
  dist := treeDist
  dist_self := by
    intro i
    simp [treeDist]
  dist_comm := by
    intro i j
    simp only [treeDist]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases hb : i.val / 2 = j.val / 2
      · rw [ite_eq_left hb, ite_eq_left hb.symm]
      · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
  dist_triangle := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [treeDist]

/-- The four test points. -/
private def testX : Fin 4 → Fin 4 := id

/-- Every point takes the other three as its neighbours. -/
private def testNbrs : Fin 4 → Finset (Fin 4) := fun i => Finset.univ.erase i

/-- The constant scale solving the scale equation at every point. -/
private noncomputable def testSig : Fin 4 → ℝ :=
  fun _ => 2 / Real.log (2 / (Real.logb 2 ((3:ℕ):ℝ) - 1))

private theorem hset0 : testNbrs 0 = {1, 2, 3} := by decide
private theorem hset1 : testNbrs 1 = {0, 2, 3} := by decide
private theorem hset2 : testNbrs 2 = {3, 0, 1} := by decide
private theorem hset3 : testNbrs 3 = {2, 0, 1} := by decide

private theorem d01 : dist (testX 0) (testX 1) = 2 := rfl
private theorem d02 : dist (testX 0) (testX 2) = 4 := rfl
private theorem d03 : dist (testX 0) (testX 3) = 4 := rfl
private theorem d10 : dist (testX 1) (testX 0) = 2 := rfl
private theorem d12 : dist (testX 1) (testX 2) = 4 := rfl
private theorem d13 : dist (testX 1) (testX 3) = 4 := rfl
private theorem d23 : dist (testX 2) (testX 3) = 2 := rfl
private theorem d20 : dist (testX 2) (testX 0) = 4 := rfl
private theorem d21 : dist (testX 2) (testX 1) = 4 := rfl
private theorem d32 : dist (testX 3) (testX 2) = 2 := rfl
private theorem d30 : dist (testX 3) (testX 0) = 4 := rfl
private theorem d31 : dist (testX 3) (testX 1) = 4 := rfl

private theorem hT1 : (1:ℝ) < Real.logb 2 ((3:ℕ):ℝ) := by
  have h := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < ((3:ℕ):ℝ) by norm_num)
  rwa [Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)] at h

private theorem hlogb24 : Real.logb 2 4 = 2 := by
  have h : (4:ℝ) = (2:ℝ) ^ (2:ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]
  norm_num

private theorem hT2 : Real.logb 2 ((3:ℕ):ℝ) < 2 := by
  have h := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (show (0:ℝ) < ((3:ℕ):ℝ) by norm_num)
    (show ((3:ℕ):ℝ) < (4:ℝ) by norm_num)
  rwa [hlogb24] at h

private theorem hT3 : Real.logb 2 ((3:ℕ):ℝ) < 3 := lt_trans hT2 (by norm_num)

private theorem hLpos : 0 < Real.log (2 / (Real.logb 2 ((3:ℕ):ℝ) - 1)) := by
  apply Real.log_pos
  have h3 := hT3
  have h1 := hT1
  rw [one_lt_div (sub_pos.mpr h1)]
  linarith

private theorem hσpos : ∀ i, 0 < testSig i := by
  intro i
  simp only [testSig]
  exact div_pos (by norm_num) hLpos

private theorem hpos2 : 0 < 2 / (Real.logb 2 ((3:ℕ):ℝ) - 1) :=
  div_pos (by norm_num) (sub_pos.mpr hT1)

/-- The exponential factor at excess `2` equals `(log₂ 3 - 1) / 2`. -/
private theorem hexp (p : Fin 4) :
    Real.exp (-(2 / testSig p)) = (Real.logb 2 ((3:ℕ):ℝ) - 1) / 2 := by
  have hL0 : Real.log (2 / (Real.logb 2 ((3:ℕ):ℝ) - 1)) ≠ 0 := ne_of_gt hLpos
  have h2σ : 2 / testSig p = Real.log (2 / (Real.logb 2 ((3:ℕ):ℝ) - 1)) := by
    simp only [testSig]
    field_simp
  rw [h2σ, Real.exp_neg, Real.exp_log hpos2, inv_div]

/-- A neighbour at positive distance gives `hpos`. -/
private theorem hpos_of_data (p a : Fin 4) (hmem : a ∈ testNbrs p)
    (hpos : 0 < dist (testX p) (testX a)) : (posNbrs testX testNbrs p).Nonempty := by
  refine ⟨a, ?_⟩
  simp only [posNbrs, Finset.mem_filter]
  exact ⟨hmem, hpos⟩

/-- From the neighbour data at `p`: `ρ = 2`, the within-`ρ` set, and the scale equation. -/
private theorem data_bundle (p a b c : Fin 4) (hset : testNbrs p = {a, b, c})
    (hda : dist (testX p) (testX a) = 2) (hdb : dist (testX p) (testX b) = 4)
    (hdc : dist (testX p) (testX c) = 4)
    (hne1 : a ∉ ({b, c} : Finset (Fin 4))) (hne2 : b ∉ ({c} : Finset (Fin 4)))
    (h : (posNbrs testX testNbrs p).Nonempty) :
    localScale testX testNbrs p h = 2 ∧
      (testNbrs p).filter (fun j => dist (testX p) (testX j) ≤ localScale testX testNbrs p h)
        = {a} ∧
      scaleSum testX testNbrs p h (testSig p) = Real.logb 2 ((3:ℕ):ℝ) := by
  have hposs : posNbrs testX testNbrs p = {a, b, c} := by
    have hall : ∀ j ∈ testNbrs p, 0 < dist (testX p) (testX j) := by
      intro j hj
      simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · norm_num [hda]
      · norm_num [hdb]
      · norm_num [hdc]
    have hfilter := Finset.filter_true_of_mem hall
    simp only [posNbrs, hfilter]
    exact hset
  have hρ : localScale testX testNbrs p h = 2 := by
    apply le_antisymm
    · simp only [localScale, Finset.inf'_le_iff]
      refine ⟨a, ?_, ?_⟩
      · rw [hposs]; simp
      · norm_num [hda]
    · simp only [localScale, Finset.le_inf'_iff]
      intro j hj
      simp only [hposs, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · norm_num [hda]
      · norm_num [hdb]
      · norm_num [hdc]
  have hfilt : (testNbrs p).filter
      (fun j => dist (testX p) (testX j) ≤ localScale testX testNbrs p h) = {a} := by
    rw [hρ]
    ext j
    simp only [Finset.mem_filter, hset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hle⟩
      rcases hj with rfl | rfl | rfl
      · rfl
      · norm_num [hdb] at hle
      · norm_num [hdc] at hle
    · intro hj
      rw [hj]
      exact ⟨Or.inl rfl, by norm_num [hda]⟩
  have hsum : scaleSum testX testNbrs p h (testSig p) = Real.logb 2 ((3:ℕ):ℝ) := by
    have e1 : max 0 (dist (testX p) (testX a) - localScale testX testNbrs p h) = 0 := by
      rw [hda, hρ, sub_self]
      exact max_eq_right (le_refl 0)
    have e2 : max 0 (dist (testX p) (testX b) - localScale testX testNbrs p h) = 2 := by
      have h42 : (4:ℝ) - 2 = 2 := by norm_num
      rw [hdb, hρ, h42]
      exact max_eq_right (by norm_num)
    have e3 : max 0 (dist (testX p) (testX c) - localScale testX testNbrs p h) = 2 := by
      have h42 : (4:ℝ) - 2 = 2 := by norm_num
      rw [hdc, hρ, h42]
      exact max_eq_right (by norm_num)
    simp only [scaleSum, hset, Finset.sum_insert hne1, Finset.sum_insert hne2,
      Finset.sum_singleton]
    rw [e1, e2, e3, zero_div, neg_zero, Real.exp_zero, hexp p]
    ring
  exact ⟨hρ, hfilt, hsum⟩

private theorem hcardT : ∀ i, (testNbrs i).card = 3 := by
  intro i
  fin_cases i <;> decide

private theorem testHpos : ∀ p, (posNbrs testX testNbrs p).Nonempty := by
  intro p
  fin_cases p
  · exact hpos_of_data 0 1 (by decide) (by norm_num [d01])
  · exact hpos_of_data 1 0 (by decide) (by norm_num [d10])
  · exact hpos_of_data 2 3 (by decide) (by norm_num [d23])
  · exact hpos_of_data 3 2 (by decide) (by norm_num [d32])

private theorem hcount0 : (((testNbrs 0).filter
    (fun j => dist (testX 0) (testX j) ≤ localScale testX testNbrs 0 (testHpos 0))).card : ℝ) <
    Real.logb 2 ((3:ℕ):ℝ) := by
  have hb := data_bundle 0 1 2 3 hset0 d01 d02 d03 (by decide) (by decide) (testHpos 0)
  simp only [hb.2.1, Finset.card_singleton, Nat.cast_one]
  exact hT1

private theorem hcount1 : (((testNbrs 1).filter
    (fun j => dist (testX 1) (testX j) ≤ localScale testX testNbrs 1 (testHpos 1))).card : ℝ) <
    Real.logb 2 ((3:ℕ):ℝ) := by
  have hb := data_bundle 1 0 2 3 hset1 d10 d12 d13 (by decide) (by decide) (testHpos 1)
  simp only [hb.2.1, Finset.card_singleton, Nat.cast_one]
  exact hT1

private theorem hcount2 : (((testNbrs 2).filter
    (fun j => dist (testX 2) (testX j) ≤ localScale testX testNbrs 2 (testHpos 2))).card : ℝ) <
    Real.logb 2 ((3:ℕ):ℝ) := by
  have hb := data_bundle 2 3 0 1 hset2 d23 d20 d21 (by decide) (by decide) (testHpos 2)
  simp only [hb.2.1, Finset.card_singleton, Nat.cast_one]
  exact hT1

private theorem hcount3 : (((testNbrs 3).filter
    (fun j => dist (testX 3) (testX j) ≤ localScale testX testNbrs 3 (testHpos 3))).card : ℝ) <
    Real.logb 2 ((3:ℕ):ℝ) := by
  have hb := data_bundle 3 2 0 1 hset3 d32 d30 d31 (by decide) (by decide) (testHpos 3)
  simp only [hb.2.1, Finset.card_singleton, Nat.cast_one]
  exact hT1

private theorem testHcount : ∀ p, (((testNbrs p).filter
    (fun j => dist (testX p) (testX j) ≤ localScale testX testNbrs p (testHpos p))).card : ℝ) <
    Real.logb 2 ((3:ℕ):ℝ) := by
  intro p
  fin_cases p
  · exact hcount0
  · exact hcount1
  · exact hcount2
  · exact hcount3

private theorem testHσ : ∀ i, 0 < testSig i ∧
    scaleSum testX testNbrs i (testHpos i) (testSig i) = Real.logb 2 ((3:ℕ):ℝ) := by
  intro i
  fin_cases i
  · have hb := data_bundle 0 1 2 3 hset0 d01 d02 d03 (by decide) (by decide) (testHpos 0)
    exact ⟨hσpos 0, hb.2.2⟩
  · have hb := data_bundle 1 0 2 3 hset1 d10 d12 d13 (by decide) (by decide) (testHpos 1)
    exact ⟨hσpos 1, hb.2.2⟩
  · have hb := data_bundle 2 3 0 1 hset2 d23 d20 d21 (by decide) (by decide) (testHpos 2)
    exact ⟨hσpos 2, hb.2.2⟩
  · have hb := data_bundle 3 2 0 1 hset3 d32 d30 d31 (by decide) (by decide) (testHpos 3)
    exact ⟨hσpos 3, hb.2.2⟩

/-- Directed weights off the neighbour sets vanish. -/
private theorem hA00 : dirMatrix testX testNbrs testHpos testSig 0 0 = 0 := by
  simp only [dirMatrix, Matrix.of_apply]
  rw [ite_eq_right (show (0:Fin 4) ∉ testNbrs 0 by decide)]

/-- The directed weight to a nearest neighbour is `1`. -/
private theorem hA01 : dirMatrix testX testNbrs testHpos testSig 0 1 = 1 := by
  have hmem : (1:Fin 4) ∈ testNbrs 0 := by decide
  have hb := data_bundle 0 1 2 3 hset0 d01 d02 d03 (by decide) (by decide) (testHpos 0)
  simp only [dirMatrix, Matrix.of_apply]
  rw [ite_eq_left hmem, d01, hb.1, sub_self, max_eq_right (le_refl 0), zero_div,
    neg_zero, Real.exp_zero]

/-- The directed weight beyond `ρ` is the interior value `(log₂ 3 - 1) / 2`. -/
private theorem hA02 : dirMatrix testX testNbrs testHpos testSig 0 2
    = (Real.logb 2 ((3:ℕ):ℝ) - 1) / 2 := by
  have hmem : (2:Fin 4) ∈ testNbrs 0 := by decide
  have h42 : (4:ℝ) - 2 = 2 := by norm_num
  have hb := data_bundle 0 1 2 3 hset0 d01 d02 d03 (by decide) (by decide) (testHpos 0)
  simp only [dirMatrix, Matrix.of_apply]
  rw [ite_eq_left hmem, d02, hb.1, h42, max_eq_right (by norm_num : (0:ℝ) ≤ 2)]
  exact hexp 0

/-- The directed weight to `2` from the other side. -/
private theorem hA20 : dirMatrix testX testNbrs testHpos testSig 2 0
    = (Real.logb 2 ((3:ℕ):ℝ) - 1) / 2 := by
  have hmem : (0:Fin 4) ∈ testNbrs 2 := by decide
  have h42 : (4:ℝ) - 2 = 2 := by norm_num
  have hb := data_bundle 2 3 0 1 hset2 d23 d20 d21 (by decide) (by decide) (testHpos 2)
  simp only [dirMatrix, Matrix.of_apply]
  rw [ite_eq_left hmem, d20, hb.1, h42, max_eq_right (by norm_num : (0:ℝ) ≤ 2)]
  exact hexp 2

example : ∀ p q, dirMatrix testX testNbrs testHpos testSig p q ∈ Set.Icc (0:ℝ) 1 := by
  have hmain :=
    exists_unique_localScale_and_fuzzyGraph testX testNbrs 3 hcardT testHpos testHcount testSig
      testHσ
  exact hmain.1

example : ∀ p q, fuzzyGraph testX testNbrs testHpos testSig p q =
    fuzzyGraph testX testNbrs testHpos testSig q p := by
  have hmain :=
    exists_unique_localScale_and_fuzzyGraph testX testNbrs 3 hcardT testHpos testHcount testSig
      testHσ
  exact hmain.2.1

example (p : Fin 4) : ∃ j, j ∈ testNbrs p ∧ j ≠ p ∧ 0 < dist (testX p) (testX j) ∧
    dist (testX p) (testX j) = localScale testX testNbrs p (testHpos p) ∧
    fuzzyGraph testX testNbrs testHpos testSig p j = 1 := by
  have hmain :=
    exists_unique_localScale_and_fuzzyGraph testX testNbrs 3 hcardT testHpos testHcount testSig
      testHσ
  exact hmain.2.2 p

example : dirMatrix testX testNbrs testHpos testSig 0 0 = 0 := hA00

example : dirMatrix testX testNbrs testHpos testSig 0 1 = 1 := hA01

example : 0 < dirMatrix testX testNbrs testHpos testSig 0 2 ∧
    dirMatrix testX testNbrs testHpos testSig 0 2 < 1 := by
  rw [hA02]
  refine ⟨div_pos (sub_pos.mpr hT1) (by norm_num), ?_⟩
  rw [div_lt_one (by norm_num : (0:ℝ) < 2)]
  have h := hT3
  linarith

example : fuzzyGraph testX testNbrs testHpos testSig 0 1 = 1 := by
  simp only [fuzzyGraph, symMatrix, Matrix.of_apply]
  rw [hA01]
  ring

example : fuzzyGraph testX testNbrs testHpos testSig 0 2
    = 1 - (1 - (Real.logb 2 ((3:ℕ):ℝ) - 1) / 2) * (1 - (Real.logb 2 ((3:ℕ):ℝ) - 1) / 2) := by
  simp only [fuzzyGraph, symMatrix, Matrix.of_apply]
  rw [hA02, hA20]

example (p : Fin 4) (τ : ℝ) (hτ : 0 < τ)
    (h : scaleSum testX testNbrs p (testHpos p) τ = Real.logb 2 ((3 : ℕ) : ℝ)) :
    τ = testSig p := by
  obtain ⟨σ, _, hσu⟩ := (localScale_properties_and_fuzzyGraph_bounds testX testNbrs 3 hcardT
    testHpos testHcount).2.2.2.2.1 p
  exact (hσu τ ⟨hτ, h⟩).trans (hσu (testSig p) (testHσ p)).symm

example : max (dirMatrix testX testNbrs testHpos testSig 0 2)
    (dirMatrix testX testNbrs testHpos testSig 2 0) ≤
      fuzzyGraph testX testNbrs testHpos testSig 0 2 :=
  ((localScale_properties_and_fuzzyGraph_bounds testX testNbrs 3 hcardT testHpos
    testHcount).2.2.2.2.2 testSig testHσ).2 0 2

#print axioms localScale_properties_and_fuzzyGraph_bounds

end DomainsTest.Biology.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph
