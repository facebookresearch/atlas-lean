/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.ResidueSampling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

local notation "residues[" N ", " m "]" =>
  PMF.map (fun x : Fin N => Fin.ofNat m (Fin.val x)) (PMF.uniformFintype (Fin N))

-- Enumerate inputs directly, using only Mathlib's `map_apply` and the uniform atom API.
private theorem sampleAtom (N m : ℕ) [NeZero N] [NeZero m] (j : Fin m) :
    (residues[N, m] j).toReal = ∑ x : Fin N, if j = Fin.ofNat m x.val then (N : ℝ)⁻¹ else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]
    · simp
  · intro x _
    split_ifs with h
    · exact PMF.apply_ne_top _ _
    · simp

-- The four words give residues 0, 1, 2, 0, not a uniform output on three residues.
private theorem modThreeTwoBits :
    (residues[4, 3] 0).toReal = 1 / 2 ∧ (residues[4, 3] 1).toReal = 1 / 4 ∧
      (residues[4, 3] 2).toReal = 1 / 4 := by
  simp only [sampleAtom]
  norm_num [Fin.sum_univ_succ, Fin.ext_iff, Fin.ofNat]

-- Only {0} has excess mass. Use the Hahn characterization to check the actual
-- distance, not just one event's discrepancy (which would miss a scaling error).
example : totalVariationDist residues[4, 3].toMeasure (PMF.uniformFintype (Fin 3)).toMeasure =
    1 / 6 := by
  classical
  let p := residues[4, 3]
  let u := PMF.uniformFintype (Fin 3)
  let A : Set (Fin 3) := {0}
  have hu (j : Fin 3) : (u j).toReal = 1 / 3 := by
    norm_num [u, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hmono (q q' : PMF (Fin 3)) {s : Set (Fin 3)}
      (h : ∀ j ∈ s, (q j).toReal ≤ (q' j).toReal) :
      q.toMeasure.restrict s ≤ q'.toMeasure.restrict s := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht, ← Set.coe_toFinset (t ∩ s),
      PMF.toMeasure_apply_finset, PMF.toMeasure_apply_finset]
    refine Finset.sum_le_sum fun j hj => ?_
    exact (ENNReal.toReal_le_toReal (q.apply_ne_top _) (q'.apply_ne_top _)).mp
      (h j (Set.mem_toFinset.mp hj).2)
  have hHahn : IsHahnDecomposition u.toMeasure p.toMeasure A := by
    refine ⟨MeasurableSet.singleton 0, hmono u p ?_, hmono p u ?_⟩
    · intro j hj
      obtain rfl := Set.mem_singleton_iff.mp hj
      change (u 0).toReal ≤ (residues[4, 3] 0).toReal
      rw [hu, modThreeTwoBits.1]
      norm_num
    · intro j hj
      rw [hu]
      fin_cases j
      · exact (hj (Set.mem_singleton _)).elim
      · change (residues[4, 3] 1).toReal ≤ _
        rw [modThreeTwoBits.2.1]
        norm_num
      · change (residues[4, 3] 2).toReal ≤ _
        rw [modThreeTwoBits.2.2]
        norm_num
  change totalVariationDist p.toMeasure u.toMeasure = _
  rw [totalVariationDist_comm,
    MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition hHahn]
  change (p.toMeasure {0}).toReal - (u.toMeasure {0}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change (residues[4, 3] 0).toReal - (u 0).toReal = _
  rw [modThreeTwoBits.1, hu]
  norm_num

-- Too few bits: residue 2 is absent, and the floor lower bound is zero.
example : (residues[2, 3] 2).toReal = 0 := by
  simp only [sampleAtom]
  norm_num [Fin.sum_univ_succ, Fin.ext_iff, Fin.ofNat]

-- Zero bits and modulus one: the only word lands at the only residue.
example : (residues[1, 1] 0).toReal = 1 := by
  simp only [sampleAtom]
  norm_num [Fin.sum_univ_succ, Fin.ext_iff, Fin.ofNat]

-- When four inputs split evenly over two residues, total variation is exactly zero.
example : totalVariationDist residues[4, 2].toMeasure (PMF.uniformFintype (Fin 2)).toMeasure = 0 := by
  have h : residues[4, 2] = PMF.uniformFintype (Fin 2) := by
    ext j
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    fin_cases j <;> simp only [sampleAtom] <;>
      norm_num [Fin.sum_univ_succ, Fin.ext_iff, Fin.ofNat, ENNReal.toReal_inv]
  rw [h, totalVariationDist_self]

-- Three bits are `clog 2 3 + 1`. The counts are 3, 3, 2; every event differs
-- from uniform by at most 1/12, below the promised 1/2 at this bit length.
example (s : Finset (Fin 3)) :
    |residues[8, 3].toMeasure.real (s : Set (Fin 3)) -
      (PMF.uniformFintype (Fin 3)).toMeasure.real (s : Set (Fin 3))| ≤ 1 / 12 := by
  classical
  have hmass (q : PMF (Fin 3)) :
      q.toMeasure.real (s : Set (Fin 3)) = ∑ j : Fin 3, if j ∈ s then (q j).toReal else 0 := by
    rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum]
    · simp [Finset.sum_ite_mem]
    · exact fun j _ => q.apply_ne_top j
  rw [hmass, hmass]
  simp only [Fin.sum_univ_three, sampleAtom, PMF.uniformFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  split_ifs <;> norm_num [Fin.sum_univ_succ, Fin.ext_iff, Fin.ofNat]

-- Client: access the pointwise floor and distance bounds at a non-power-of-two modulus.
example : (1 : ℝ) / 4 ≤ (residues[4, 3] 1).toReal ∧
    totalVariationDist residues[8, 3].toMeasure (PMF.uniformFintype (Fin 3)).toMeasure ≤ 1 / 2 := by
  have hb := (uniform_residue_bounds 3).1 2
  have hn := ((uniform_residue_bounds 3).2 1).1
  have hclog : Nat.clog 2 3 = 2 := by decide
  rw [hclog] at hn
  refine ⟨?_, ?_⟩
  · simpa using (hb.2.2 1).2
  · simpa using hn
