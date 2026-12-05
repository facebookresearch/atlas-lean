/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.GammaCentroid
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# γ-centroid RNA secondary structure tests

The sequence `(1, 0, 1)` over the alphabet `Bool`, with `a` pairing `b` exactly when `a ≠ b` and
minimum hairpin `m = 0`, has the candidate pairs `(0, 1)` and `(1, 2)`, which share position `1`:
its secondary structures are `∅`, `{(0, 1)}` and `{(1, 2)}`. McCaskill's product-weight ensemble
`E = SparseSankoff.ofWeight pairB 0 s₃ w`, with the base-pair weights `w 0 1 = 3` and `w i j = 1`
otherwise, weights them `1`, `3` and `1` (products over their pairs), so it has total weight
`Z = 1 + 3 + 1 = 5` and base-pair probabilities `3/5` for `(0, 1)`, `1/5` for
`(1, 2)` and `0` for every other pair; the two conflicting pairs have probabilities of sum
`4/5 ≤ 1`.

* For `γ = 1` (threshold `1/2`) the threshold structure is `{(0, 1)}`, and since no base-pair
  probability equals `1/2` it is the only secondary structure whose vector is a `1`-centroid
  estimator: `∅` and `{(1, 2)}` are not.
* For `γ = 1/2` (threshold `2/3 > 3/5`) the threshold structure is `∅`, the only secondary
  structure whose vector is a `1/2`-centroid estimator: `{(0, 1)}` is not.
* The posterior gives the vector of `{(0, 1)}` the weight `3/5`, and its marginal at `(0, 1)` is
  the base-pair probability `3/5`.
* The thresholding theorem also applies to the Boltzmann ensemble of any loop energy model, whose
  total weight is positive.
-/

open Cslib.Bioinformatics.GammaCentroid Cslib.Bioinformatics.RNA.Nussinov
  Cslib.Bioinformatics.RNA.PartitionFunction
open Cslib.Bioinformatics.RNA.SparseSankoff (Ensemble ofWeight boltzmann pairProb_ofWeight)

namespace Cslib.Bioinformatics.RNA.GammaCentroid.Test

/-- Complementarity on `Bool`: `a` pairs with `b` exactly when `a ≠ b`. -/
abbrev pairB (a b : Bool) : Prop := a ≠ b

/-- The sequence `(1, 0, 1)`. -/
def s₃ : List Bool := [true, false, true]

/-- Weight `3` for the pair `(0, 1)` and `1` for every other pair. -/
noncomputable def w (i j : ℕ) : ℝ := if (i, j) = (0, 1) then 3 else 1

theorem w_nonneg : ∀ i j, 0 ≤ w i j := by
  intro i j
  unfold w
  split_ifs <;> norm_num

-- The secondary structures of `(1, 0, 1)`: `(0, 2)` joins two equal bases, and `(0, 1)` and
-- `(1, 2)` share position `1`.
theorem structures_s₃ : structures pairB 0 s₃ = {∅, {(0, 1)}, {(1, 2)}} := by
  ext P
  rw [mem_structures]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hP
    have hsub : ∀ p ∈ P, p = (0, 1) ∨ p = (1, 2) := by
      intro p hp
      have hl := hP.loop p hp
      obtain ⟨a, b, ha, hb, hab⟩ := hP.compl p hp
      have h1 : p.1 < 3 := (List.getElem?_eq_some_iff.mp ha).choose
      have h2 : p.2 < 3 := (List.getElem?_eq_some_iff.mp hb).choose
      obtain ⟨x, y⟩ := p
      simp only at hl h1 h2 ha hb
      interval_cases x <;> interval_cases y <;> simp_all [s₃]
    have hnot : ¬((0, 1) ∈ P ∧ (1, 2) ∈ P) := fun ⟨h01, h12⟩ =>
      (hP.disjoint (0, 1) h01 (1, 2) h12 (by decide)).2.2.1 rfl
    by_cases h01 : (0, 1) ∈ P <;> by_cases h12 : (1, 2) ∈ P
    · exact absurd ⟨h01, h12⟩ hnot
    · refine Or.inr (Or.inl (Finset.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩))
      · rcases hsub p hp with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact absurd hp h12
      · rw [Finset.mem_singleton.mp hp]
        exact h01
    · refine Or.inr (Or.inr (Finset.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩))
      · rcases hsub p hp with rfl | rfl
        · exact absurd hp h01
        · exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton.mp hp]
        exact h12
    · refine Or.inl (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
      rcases hsub p hp with rfl | rfl
      · exact h01 hp
      · exact h12 hp
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · refine ⟨by simp, ?_, by simp, by simp⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨true, false, rfl, rfl, by decide⟩
    · refine ⟨by simp, ?_, by simp, by simp⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨false, true, rfl, rfl, by decide⟩

-- The total weight `Z = 1 + 3 + 1 = 5`.
theorem total_weight : ∑ P ∈ structures pairB 0 s₃, weight w P = 5 := by
  rw [structures_s₃, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [weight, w]

-- The base-pair probabilities: `3/5` for `(0, 1)`, `1/5` for `(1, 2)`, `0` otherwise.
theorem pairProb_s₃ (i j : ℕ) :
    pairProb pairB 0 s₃ w i j =
      if (i, j) = (0, 1) then 3 / 5 else if (i, j) = (1, 2) then 1 / 5 else 0 := by
  rw [pairProb, total_weight, structures_s₃]
  have hw01 : weight w {(0, 1)} = 3 := by norm_num [weight, w]
  have hw12 : weight w {(1, 2)} = 1 := by norm_num [weight, w]
  split_ifs with h01 h12
  · simp only [h01]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [hw01]
  · simp only [h12]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [hw12]
  · rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [h01, h12]

-- The two conflicting pairs `(0, 1)` and `(1, 2)` have base-pair probabilities of sum `4/5`.
example : pairProb pairB 0 s₃ w 0 1 + pairProb pairB 0 s₃ w 1 2 = 4 / 5 := by
  rw [pairProb_s₃, pairProb_s₃]
  norm_num

/-- McCaskill's product-weight ensemble of the base-pair weights `w`. -/
noncomputable abbrev E : Ensemble pairB 0 s₃ ℝ := ofWeight pairB 0 s₃ w w_nonneg

-- Its base-pair probabilities are those of the McCaskill module.
theorem pairProb_E (q : ℕ × ℕ) : E.pairProb q = pairProb pairB 0 s₃ w q.1 q.2 :=
  pairProb_ofWeight pairB 0 s₃ w w_nonneg q

-- The marginal of the posterior at `(0, 1)` is the base-pair probability `3/5`.
example : marginal (structurePosterior E)
    ((⟨0, by decide⟩ : Fin s₃.length), (⟨1, by decide⟩ : Fin s₃.length)) = 3 / 5 := by
  rw [marginal_structurePosterior, pairProb_E, pairProb_s₃]
  norm_num

-- The posterior gives the vector of `{(0, 1)}` the weight `3/5`.
example : structurePosterior E (toVector s₃ {(0, 1)}) = 3 / 5 := by
  have hmem : ({(0, 1)} : Finset (ℕ × ℕ)) ∈ structures pairB 0 s₃ := by
    rw [structures_s₃]
    simp
  have hfilt : ({P ∈ structures pairB 0 s₃ | toVector s₃ P = toVector s₃ {(0, 1)}} :
      Finset (Finset (ℕ × ℕ))) = {{(0, 1)}} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hP, h⟩
      exact toVector_injOn hP hmem h
    · rintro rfl
      exact ⟨hmem, rfl⟩
  change (∑ P ∈ structures pairB 0 s₃ with toVector s₃ P = toVector s₃ {(0, 1)}, weight w P) /
    ∑ P ∈ structures pairB 0 s₃, weight w P = 3 / 5
  rw [hfilt, total_weight, Finset.sum_singleton]
  norm_num [weight, w]

/-! ### Thresholds `1/2` and `2/3` -/

theorem thresholdStructure_one : thresholdStructure E (1 / (1 + 1)) = {(0, 1)} := by
  ext p
  simp only [thresholdStructure, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    pairProb_E, pairProb_s₃, Prod.mk.eta, Finset.mem_singleton]
  by_cases h01 : p = (0, 1)
  · subst h01
    norm_num [s₃]
  · by_cases h12 : p = (1, 2)
    · subst h12
      norm_num
    · simp [h01, h12]

theorem thresholdStructure_half : thresholdStructure E (1 / (1 / 2 + 1)) = ∅ := by
  ext p
  simp only [thresholdStructure, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    pairProb_E, pairProb_s₃, Prod.mk.eta, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  split_ifs at h <;> norm_num at h

theorem pairProb_ne_one (i j : ℕ) (_ : i < s₃.length) (_ : j < s₃.length) :
    pairProb pairB 0 s₃ w i j ≠ 1 / (1 + 1) := by
  rw [pairProb_s₃]
  split_ifs <;> norm_num

theorem pairProb_ne_half (i j : ℕ) (_ : i < s₃.length) (_ : j < s₃.length) :
    pairProb pairB 0 s₃ w i j ≠ 1 / (1 / 2 + 1) := by
  rw [pairProb_s₃]
  split_ifs <;> norm_num

-- `γ = 1`: the vector of `{(0, 1)}` is a `1`-centroid estimator, and `{(0, 1)}` is the only
-- secondary structure with that property; `∅` and `{(1, 2)}` are not.
example : IsGammaCentroidEstimator (structurePosterior E) 1 (structureVectors pairB 0 s₃)
    (toVector s₃ {(0, 1)}) := by
  have h := (thresholdStructure_ofWeight_isGammaCentroidEstimator (pair := pairB) (m := 0)
    (s := s₃) w_nonneg zero_le_one le_rfl).2.2.1
  rwa [thresholdStructure_one] at h

theorem eq_of_one {P : Finset (ℕ × ℕ)} (hP : P ∈ structures pairB 0 s₃)
    (h : IsGammaCentroidEstimator (structurePosterior E) 1 (structureVectors pairB 0 s₃)
      (toVector s₃ P)) : P = {(0, 1)} := by
  have := (thresholdStructure_ofWeight_isGammaCentroidEstimator (pair := pairB) (m := 0)
    (s := s₃) w_nonneg zero_le_one le_rfl).2.2.2 pairProb_ne_one P hP h
  rwa [thresholdStructure_one] at this

example : ¬IsGammaCentroidEstimator (structurePosterior E) 1 (structureVectors pairB 0 s₃)
    (toVector s₃ ∅) := fun h =>
  absurd (eq_of_one (by rw [structures_s₃]; simp) h) (by decide)

example : ¬IsGammaCentroidEstimator (structurePosterior E) 1 (structureVectors pairB 0 s₃)
    (toVector s₃ {(1, 2)}) := fun h =>
  absurd (eq_of_one (by rw [structures_s₃]; simp) h) (by decide)

-- `γ = 1/2`, from the theorem for any ensemble of positive total weight: the vector of `∅` is a
-- `1/2`-centroid estimator, the only one among the secondary structures; `{(0, 1)}` is not.
example : IsGammaCentroidEstimator (structurePosterior E) (1 / 2) (structureVectors pairB 0 s₃)
    (toVector s₃ ∅) := by
  have h := (thresholdStructure_isGammaCentroidEstimator E (sum_weight_ofWeight_pos w_nonneg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2.1
  rwa [thresholdStructure_half] at h

example : ¬IsGammaCentroidEstimator (structurePosterior E) (1 / 2) (structureVectors pairB 0 s₃)
    (toVector s₃ {(0, 1)}) := by
  intro h
  have hne (i j : ℕ) (hi : i < s₃.length) (hj : j < s₃.length) :
      E.pairProb (i, j) ≠ 1 / (1 / 2 + 1) := by
    rw [pairProb_E]
    exact pairProb_ne_half i j hi hj
  have := (thresholdStructure_isGammaCentroidEstimator E (sum_weight_ofWeight_pos w_nonneg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2.2 hne {(0, 1)}
    (by rw [structures_s₃]; simp) h
  rw [thresholdStructure_half] at this
  exact absurd this (by decide)

-- The Boltzmann ensemble of any loop energy model meets the hypotheses of the thresholding
-- theorem.
example (L : Zuker.LoopEnergy) (RT : ℝ) :
    IsStructure pairB 0 s₃ (thresholdStructure (boltzmann pairB 0 s₃ L RT) (1 / (1 + 1))) ∧
      IsGammaCentroidEstimator (structurePosterior (boltzmann pairB 0 s₃ L RT)) 1
        (structureVectors pairB 0 s₃)
        (toVector s₃ (thresholdStructure (boltzmann pairB 0 s₃ L RT) (1 / (1 + 1)))) :=
  let h := thresholdStructure_isGammaCentroidEstimator (boltzmann pairB 0 s₃ L RT)
    (sum_weight_boltzmann_pos L RT) zero_le_one le_rfl
  ⟨h.1, h.2.1⟩

end Cslib.Bioinformatics.RNA.GammaCentroid.Test
