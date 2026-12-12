/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ElementaryModes
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for elementary modes and split flux cones

The networks `[1, -1]` and `[1, -1, 0]` exercise irreversible rays, opposite reversible
directions, nonzero-column two-cycles, recovery, and the exclusion of zero-column two-cycles. The
last section applies `elementaryMode_determined_by_support` to `[1, -1]`: its length bound gives
`rank [1, -1] = 1`, and the modes `(1, 1)` and `(3, 3)` differ by the factor `3`.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Lemma 1 and Theorem 1
(proofs in Methods), https://doi.org/10.1186/1471-2105-5-175.
-/

namespace DomainsTest.Biology.ElementaryModes

open WantedExt.Biology.ElementaryModesWanted
open scoped Matrix

private def network : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private theorem constant_mode (rev : Finset (Fin 2)) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i : Fin 2, i ∉ rev → 0 ≤ a) :
    IsElementaryMode (fluxCone network {i | i ∉ rev}) (fun _ => a) := by
  refine ⟨⟨?_, fun i hi => hp i hi⟩, ?_, ?_⟩
  · ext k
    fin_cases k
    simp [network, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    exact ha (congrFun h 0)
  · intro w hw hnz hs
    have heq : w 0 = w 1 := by
      have h := congrFun hw.1 0
      simp [network, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    have hw0 : w 0 ≠ 0 := by
      intro h
      apply hnz
      ext i
      fin_cases i <;> simp_all
    have hsupport : Function.support w = Set.univ := by
      have hw1 : w 1 ≠ 0 := heq ▸ hw0
      ext i
      fin_cases i <;> simp [Function.mem_support, hw0, hw1]
    have hv : Function.support (fun _ : Fin 2 => a) = Set.univ := by
      ext i
      simp [Function.mem_support, ha]
    rw [hsupport, hv] at hs
    exact (Set.ssubset_iff_subset_ne.mp hs).2 rfl

example : IsExtremeRay (fluxCone network {i | i ∉ (∅ : Finset (Fin 2))})
    (fun _ => 1) := by
  apply ((elementaryModes_split_iff 1 2 network ∅).2.1 rfl _).mp
  exact constant_mode ∅ 1 (by norm_num) (by intros; norm_num)

example : (fluxCone (splitMatrix network Finset.univ) Set.univ :
    ConvexCone ℝ (SplitReaction (Finset.univ : Finset (Fin 2)) → ℝ)).Salient :=
  (elementaryModes_split_iff 1 2 network Finset.univ).1

example : ∀ a ∈ ({1, -1} : Finset ℝ),
    IsExtremeRay (fluxCone (splitMatrix network Finset.univ) Set.univ)
      (reconfigure Finset.univ (fun _ => a)) ∧
    ∃ w : SplitReaction (Finset.univ : Finset (Fin 2)) → ℝ,
      IsExtremeRay (fluxCone (splitMatrix network Finset.univ) Set.univ) w ∧
        ¬ IsFutileTwoCycle network Finset.univ w ∧ mapBack Finset.univ w = (fun _ => a) := by
  intro a ha
  have hnz : a ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num
  have hm := constant_mode Finset.univ a hnz (by simp)
  have h := elementaryModes_split_iff 1 2 network Finset.univ
  have hs := (h.2.2.2.1 _).mpr (Or.inl ⟨fun _ => a, hm, rfl⟩)
  exact ⟨(h.2.2.1 _).mp hs, (h.2.2.2.2 _).mp hm⟩

private def reversibleReaction : {i : Fin 2 // i ∈ (Finset.univ : Finset (Fin 2))} :=
  ⟨0, Finset.mem_univ _⟩

example : IsElementaryMode (fluxCone (splitMatrix network Finset.univ) Set.univ)
      ((2 : ℝ) • twoCycle Finset.univ reversibleReaction) ∧
    IsExtremeRay (fluxCone (splitMatrix network Finset.univ) Set.univ)
      ((2 : ℝ) • twoCycle Finset.univ reversibleReaction) ∧
    mapBack Finset.univ ((2 : ℝ) • twoCycle Finset.univ reversibleReaction) = 0 := by
  have h := elementaryModes_split_iff 1 2 network Finset.univ
  have hc : IsFutileTwoCycle network Finset.univ
      ((2 : ℝ) • twoCycle Finset.univ reversibleReaction) := by
    refine ⟨reversibleReaction, ?_, 2, by norm_num, rfl⟩
    intro hz
    have he := congrFun hz 0
    norm_num [network, reversibleReaction] at he
  have hm := (h.2.2.2.1 _).mpr (Or.inr hc)
  refine ⟨hm, (h.2.2.1 _).mp hm, ?_⟩
  ext i
  fin_cases i <;> norm_num [mapBack, twoCycle, reversibleReaction, Subtype.ext_iff]

private def zeroColumnNetwork : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, 0]

private def zeroReversible : Finset (Fin 3) := {2}

private def zeroReaction : {i : Fin 3 // i ∈ zeroReversible} := ⟨2, by simp [zeroReversible]⟩

private theorem zero_column_mode (a : ℝ) (ha : a ≠ 0) :
    IsElementaryMode (fluxCone zeroColumnNetwork {i | i ∉ zeroReversible})
      (Pi.single 2 a) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext k
    fin_cases k
    simp [zeroColumnNetwork, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro i hi
    change i ∉ zeroReversible at hi
    have hne : i ≠ 2 := by simpa [zeroReversible] using hi
    simp [hne]
  · intro h
    exact ha (by simpa using congrFun h 2)
  · intro w _ hnz hs
    rw [Pi.support_single_of_ne ha] at hs
    have hw2 : w 2 ≠ 0 := by
      intro hw2
      apply hnz
      ext i
      by_cases hi : i = 2
      · simpa [hi] using hw2
      · by_contra hwi
        have h := hs.le hwi
        simp [hi] at h
    apply (Set.ssubset_iff_subset_ne.mp hs).2
    ext i
    by_cases hi : i = 2
    · simp [Function.mem_support, hi, hw2]
    · have hwi : w i = 0 := by
        by_contra hwi
        have h := hs.le hwi
        simp [hi] at h
      simp [Function.mem_support, hi, hwi]

example : IsElementaryMode (fluxCone (splitMatrix zeroColumnNetwork zeroReversible) Set.univ)
      (reconfigure zeroReversible (Pi.single 2 1)) ∧
    IsElementaryMode (fluxCone (splitMatrix zeroColumnNetwork zeroReversible) Set.univ)
      (reconfigure zeroReversible (Pi.single 2 (-1))) := by
  have h := elementaryModes_split_iff 1 3 zeroColumnNetwork zeroReversible
  constructor
  · exact (h.2.2.2.1 _).mpr (Or.inl ⟨_, zero_column_mode 1 (by norm_num), rfl⟩)
  · exact (h.2.2.2.1 _).mpr (Or.inl ⟨_, zero_column_mode (-1) (by norm_num), rfl⟩)

example : ¬ IsElementaryMode (fluxCone (splitMatrix zeroColumnNetwork zeroReversible) Set.univ)
    (twoCycle zeroReversible zeroReaction) := by
  intro hm
  have h := elementaryModes_split_iff 1 3 zeroColumnNetwork zeroReversible
  rcases (h.2.2.2.1 _).mp hm with ⟨v, _, he⟩ | ⟨i, hc, _, _, _⟩
  · have hf := congrFun he (.inl 2)
    have hb := congrFun he (.inr zeroReaction)
    norm_num [twoCycle, zeroReaction, reconfigure, zeroReversible] at hf hb
    by_cases hv : 0 ≤ v 2
    · rw [max_eq_right (neg_nonpos.mpr hv)] at hb
      norm_num at hb
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hv))] at hf
      norm_num at hf
  · have hi : i.val = 2 := by simpa [zeroReversible] using i.property
    apply hc
    ext k
    fin_cases k
    simp [zeroColumnNetwork, hi]

example : ¬ IsElementaryMode (fluxCone network Set.univ) 0 := by
  intro h
  exact h.2.1 rfl

example : ¬ IsExtremeRay (fluxCone network Set.univ) (Pi.single 0 1) := by
  intro h
  have hz := congrFun h.1.1 0
  norm_num [network, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hz

example : (reconfigure Finset.univ (fun _ => 1) + twoCycle Finset.univ reversibleReaction) ∈
      fluxCone (splitMatrix network Finset.univ) Set.univ ∧
    ¬ IsExtremeRay (fluxCone (splitMatrix network Finset.univ) Set.univ)
      (reconfigure Finset.univ (fun _ => 1) + twoCycle Finset.univ reversibleReaction) := by
  have h := elementaryModes_split_iff 1 2 network Finset.univ
  have hsmall := (h.2.2.2.1 _).mpr
    (Or.inl ⟨fun _ => 1, constant_mode Finset.univ 1 (by norm_num) (by simp), rfl⟩)
  have hc : IsFutileTwoCycle network Finset.univ (twoCycle Finset.univ reversibleReaction) := by
    refine ⟨reversibleReaction, ?_, 1, by norm_num, by simp⟩
    intro hz
    have he := congrFun hz 0
    norm_num [network, reversibleReaction] at he
  have hcycle := (h.2.2.2.1 _).mpr (Or.inr hc)
  refine ⟨(fluxCone (splitMatrix network Finset.univ) Set.univ).add_mem hsmall.1 hcycle.1, ?_⟩
  intro hr
  have hm := (h.2.2.1 _).mpr hr
  apply hm.2.2 _ hsmall.1 hsmall.2.1
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro j hj
    cases j with
    | inl i =>
      by_cases hi : i = reversibleReaction.val <;> simp [reconfigure, twoCycle, hi]
    | inr i => simp [reconfigure] at hj
  · intro he
    have hz : Sum.inr reversibleReaction ∈ Function.support
        (reconfigure Finset.univ (fun _ : Fin 2 => (1 : ℝ)) +
          twoCycle Finset.univ reversibleReaction) := by
      norm_num [Function.mem_support, reconfigure, twoCycle]
    rw [← he] at hz
    norm_num [Function.mem_support, reconfigure] at hz

/-! ### The support of an elementary mode determines it -/

private theorem constant_mode_univ (a : ℝ) (ha : 0 < a) :
    IsElementaryMode (fluxCone network Set.univ) (fun _ => a) := by
  have h := constant_mode ∅ a ha.ne' (fun _ _ => ha.le)
  have hs : {i : Fin 2 | i ∉ (∅ : Finset (Fin 2))} = Set.univ := by
    ext
    simp
  rwa [hs] at h

/-- The mode `(1, 1)` of `[1, -1]` involves both reactions, so the length bound
`|R(e)| ≤ rank N + 1` forces `rank [1, -1] = 1`. -/
example : network.rank = 1 := by
  have h := (elementaryMode_determined_by_support network (constant_mode_univ 1 one_pos)).2.2.2
  have hcard : Fintype.card {i : Fin 2 // (1 : ℝ) ≠ 0} = 2 := by
    rw [Fintype.card_subtype]
    simp
  have hm : network.rank ≤ 1 := by simpa using Matrix.rank_le_card_height network
  rw [hcard] at h
  omega

/-- The elementary modes `(1, 1)` and `(3, 3)` have the same support, and `(3, 3) = 3 • (1, 1)`
with a positive factor. -/
example : ∃ a : ℝ, 0 < a ∧ (fun _ : Fin 2 => (3 : ℝ)) = a • fun _ => 1 :=
  (elementaryMode_determined_by_support network (constant_mode_univ 1 one_pos)).2.2.1 _
    (constant_mode_univ 3 (by norm_num)) (by ext; simp)

/-- The steady states of `[1, -1]` on the support `{0, 1}` of `(1, 1)` form a line. -/
example : Module.finrank ℝ (LinearMap.ker (network.submatrix id
    (Subtype.val : {i : Fin 2 // (fun _ : Fin 2 => (1 : ℝ)) i ≠ 0} → Fin 2)).mulVecLin) = 1 :=
  (elementaryMode_determined_by_support network (constant_mode_univ 1 one_pos)).2.1

end DomainsTest.Biology.ElementaryModes
