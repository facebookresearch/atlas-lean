/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Module.ForestSegmentCoordinates
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the disjoint-segment norm and the coordinate space

The bounds below compute squared tests on concrete families and bound all other families
by disjointness. The completion examples check values on finitely supported vectors.
-/

open Finset UniformSpace
open MathlibExt.Analysis.ForestSegmentSpace SegmentVector

noncomputable section

private theorem test_le_norm_sq {V : Type*} [PartialOrder V] (u : V →₀ ℝ)
    {n : ℕ} (S : Fin n → Finset V)
    (hS : ∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected)
    (hD : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∑ i, (∑ v ∈ S i, u v) ^ 2 ≤ ‖ofFinsupp u‖ ^ 2 :=
  (SegmentVector.norm_le_iff u (norm_nonneg _)).mp le_rfl n S hS hD

private theorem singleton_segments {V : Type*} [PartialOrder V] {n : ℕ} (v : Fin n → V) :
    ∀ i, IsChain (· ≤ ·) (↑({v i} : Finset V) : Set V) ∧ (↑({v i} : Finset V) : Set V).OrdConnected := by
  intro i
  simp only [coe_singleton]
  exact ⟨IsChain.singleton, Set.ordConnected_singleton⟩

private theorem singleton_segments_disjoint {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → V}
    (hv : Function.Injective v) : Pairwise (fun i j => Disjoint ({v i} : Finset V) {v j}) := by
  intro i j hij
  simpa using hv.ne hij

-- If each segment's squared sum is at most the sum of its coordinate squares,
-- disjointness bounds the entire family by the sum of all coordinate squares.
private theorem test_le_sum_coord_sq {V : Type*} [Fintype V] (u : V → ℝ)
    {n : ℕ} (S : Fin n → Finset V) (hD : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hS : ∀ i, (∑ v ∈ S i, u v) ^ 2 ≤ ∑ v ∈ S i, u v ^ 2) :
    ∑ i, (∑ v ∈ S i, u v) ^ 2 ≤ ∑ v, u v ^ 2 := by
  classical
  calc
    _ ≤ ∑ i, ∑ v ∈ S i, u v ^ 2 := sum_le_sum (fun i _ => hS i)
    _ = ∑ v ∈ univ.biUnion S, u v ^ 2 := (sum_biUnion (fun _ _ _ _ h => hD h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem sum_fin_two (s : Finset (Fin 2)) (f : Fin 2 → ℝ) :
    ∑ i ∈ s, f i = (if 0 ∈ s then f 0 else 0) + (if 1 ∈ s then f 1 else 0) := by
  rw [← filter_mem_eq_of_subset (subset_univ s), sum_filter, Fin.sum_univ_two]
  simp

private def pairVector (a b : ℝ) : Fin 2 →₀ ℝ := Finsupp.single 0 a + Finsupp.single 1 b

private theorem pairVector_zero (a b : ℝ) : pairVector a b 0 = a := by
  simp [pairVector]

private theorem pairVector_one (a b : ℝ) : pairVector a b 1 = b := by
  simp [pairVector]

-- On the two-point chain the whole interval gives 3 + 4 = 7, also the ℓ¹ upper bound.
example : ‖ofFinsupp (pairVector 3 4)‖ = 7 := by
  have h := test_le_norm_sq (pairVector 3 4) (fun _ : Fin 1 => univ)
    (fun _ => ⟨fun a _ b _ _ => le_total a b, by simpa only [coe_univ] using Set.ordConnected_univ⟩)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  refine le_antisymm ((norm_le_sum_abs _).trans ?_) ?_
  · norm_num [sum_fin_two, pairVector_zero, pairVector_one]
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two, pairVector_zero, pairVector_one] at h ⊢
    exact h

-- On the same chain, cancellation makes the split into two singletons better:
-- the squared tests of the empty set, the two singletons and the whole chain are 0, 9, 16, 1.
example : ‖ofFinsupp (pairVector 3 (-4))‖ = 5 := by
  have h := test_le_norm_sq (pairVector 3 (-4)) (fun i : Fin 2 => {i})
    (singleton_segments id) (singleton_segments_disjoint Function.injective_id)
  refine le_antisymm ((SegmentVector.norm_le_iff _ (by norm_num : (0 : ℝ) ≤ 5)).mpr ?_) ?_
  · intro n S _ hD
    refine (test_le_sum_coord_sq (pairVector 3 (-4)) S hD ?_).trans ?_
    · intro i
      rw [sum_fin_two, sum_fin_two]
      simp only [pairVector_zero, pairVector_one]
      split <;> split <;> norm_num
    · norm_num [Fin.sum_univ_two, pairVector_zero, pairVector_one]
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [Fin.sum_univ_two, pairVector_zero, pairVector_one] at h ⊢
    exact h

-- On the three-point chain, the test containing just the endpoints would give 4, but
-- convexity excludes it. The allowed full interval and singleton family both give 3.
example : ‖ofFinsupp (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 (-1) + Finsupp.single 2 2)‖ = 3 := by
  let u : Fin 3 →₀ ℝ := Finsupp.single 0 2 + Finsupp.single 1 (-1) + Finsupp.single 2 2
  change ‖ofFinsupp u‖ = 3
  have hu0 : u 0 = 2 := by norm_num [u]
  have hu1 : u 1 = -1 := by norm_num [u]
  have hu2 : u 2 = 2 := by norm_num [u]
  have h := test_le_norm_sq u (fun i : Fin 3 => {i})
    (singleton_segments id) (singleton_segments_disjoint Function.injective_id)
  refine le_antisymm ((SegmentVector.norm_le_iff _ (by norm_num : (0 : ℝ) ≤ 3)).mpr ?_) ?_
  · intro n S hS hD
    refine (test_le_sum_coord_sq u S hD ?_).trans ?_
    · intro i
      have expand (f : Fin 3 → ℝ) : ∑ v ∈ S i, f v =
          (if 0 ∈ S i then f 0 else 0) + (if 1 ∈ S i then f 1 else 0) +
          (if 2 ∈ S i then f 2 else 0) := by
        rw [← filter_mem_eq_of_subset (subset_univ (S i)), sum_filter, Fin.sum_univ_three]
        simp only [mem_filter, mem_univ, true_and]
      rw [expand, expand]
      have hmid (h0 : 0 ∈ S i) (h2 : 2 ∈ S i) : 1 ∈ S i :=
        (hS i).2.out h0 h2 ⟨by decide, by decide⟩
      by_cases h0 : 0 ∈ S i <;> by_cases h1 : 1 ∈ S i <;> by_cases h2 : 2 ∈ S i
      all_goals first | exact (h1 (hmid h0 h2)).elim | norm_num [h0, h1, h2, hu0, hu1, hu2]
    · norm_num [Fin.sum_univ_three, hu0, hu1, hu2]
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [Fin.sum_univ_three, hu0, hu1, hu2] at h ⊢
    exact h

section Antichain

-- Keep the underlying vectors identical to the chain test and change only the order.
local instance : PartialOrder (Fin 2) where
  le := Eq
  lt _ _ := False
  lt_iff_le_not_ge a b := by
    change False ↔ a = b ∧ b ≠ a
    exact ⟨False.elim, fun ⟨h, h'⟩ => h' h.symm⟩
  le_refl := Eq.refl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h

-- The same positive coordinates now have norm 5: the two-point test is not a chain.
example : ‖ofFinsupp (pairVector 3 4)‖ = 5 := by
  have h := test_le_norm_sq (pairVector 3 4) (fun i : Fin 2 => {i})
    (singleton_segments id) (singleton_segments_disjoint Function.injective_id)
  refine le_antisymm ((SegmentVector.norm_le_iff _ (by norm_num : (0 : ℝ) ≤ 5)).mpr ?_) ?_
  · intro n S hS hD
    refine (test_le_sum_coord_sq (pairVector 3 4) S hD ?_).trans ?_
    · intro i
      have hex : ¬ (0 ∈ S i ∧ 1 ∈ S i) := by
        intro ⟨h0, h1⟩
        have hc := (hS i).1 h0 h1 (by decide : (0 : Fin 2) ≠ 1)
        change (0 : Fin 2) = 1 ∨ (1 : Fin 2) = 0 at hc
        exact (by decide : ¬ ((0 : Fin 2) = 1 ∨ (1 : Fin 2) = 0)) hc
      rw [sum_fin_two, sum_fin_two]
      simp only [pairVector_zero, pairVector_one]
      by_cases h0 : 0 ∈ S i <;> by_cases h1 : 1 ∈ S i
      · exact (hex ⟨h0, h1⟩).elim
      all_goals norm_num [h0, h1]
    · norm_num [Fin.sum_univ_two, pairVector_zero, pairVector_one]
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [Fin.sum_univ_two, pairVector_zero, pairVector_one] at h ⊢
    exact h

end Antichain

-- Test the empty base type, including the absence of generators of the closed span.
local instance : PartialOrder Empty where
  le _ _ := False
  lt _ _ := False
  lt_iff_le_not_ge v := v.elim
  le_refl v := v.elim
  le_trans v := v.elim
  le_antisymm v := v.elim

example (u : Empty →₀ ℝ) : ‖ofFinsupp u‖ = 0 := by
  refine le_antisymm ((SegmentVector.norm_le_iff u le_rfl).mpr ?_) (norm_nonneg _)
  intro n S _ _
  have h (i : Fin n) : S i = ∅ := eq_empty_iff_forall_notMem.mpr (fun v => v.elim)
  simp [h]

example : segmentCoordinateSpace Empty = ⊥ := by
  apply le_antisymm _ bot_le
  exact (segmentCoordinateSpace_le_iff isClosed_singleton).mpr (fun v => v.elim)

-- The embedded unit vector has norm one and two distinct evaluations distinguish it.
private theorem norm_embeddedUnit {V : Type*} [PartialOrder V] (v : V) :
    ‖(ofFinsupp (Finsupp.single v 1) : Completion (SegmentVector V))‖ = 1 := by
  classical
  rw [Completion.norm_coe]
  refine le_antisymm ((norm_le_sum_abs _).trans ?_) ?_
  · simp
  · simpa using abs_apply_le_norm (Finsupp.single v 1) v

example : ‖(ofFinsupp (Finsupp.single (0 : Fin 2) 1) : Completion (SegmentVector (Fin 2)))‖ = 1 :=
  norm_embeddedUnit 0

example : ‖coordinate (0 : Fin 2)‖ = 1 := by
  refine (norm_coordinate_le _).antisymm ?_
  simpa using (coordinate (0 : Fin 2)).unit_le_opNorm _ (le_of_eq (norm_embeddedUnit (0 : Fin 2)))

-- A client can form a linear combination in the closed submodule and evaluate it at an embedded
-- vector. The two evaluations at the input vector are 0 and 1, so the answer must be -2.
example : ∃ f : segmentCoordinateSpace (Fin 2), (f : StrongDual ℝ _)
    (ofFinsupp (Finsupp.single (1 : Fin 2) 1) : Completion (SegmentVector (Fin 2))) = -2 := by
  refine ⟨⟨coordinate (0 : Fin 2) - (2 : ℝ) • coordinate (1 : Fin 2), ?_⟩, ?_⟩
  · exact Submodule.sub_mem _ (coordinate_mem_segmentCoordinateSpace _)
      (Submodule.smul_mem _ _ (coordinate_mem_segmentCoordinateSpace _))
  · norm_num [Finsupp.single_apply]

-- Check a family with two repeated empty segments: only the first segment contributes.
private theorem norm_single_neg_three : ‖ofFinsupp (Finsupp.single (0 : Fin 2) (-3))‖ = 3 := by
  let S (i : Fin 3) : Finset (Fin 2) := if i = 0 then {0} else ∅
  have h := test_le_norm_sq (Finsupp.single (0 : Fin 2) (-3)) S
    (fun i => by
      by_cases hi : i = 0
      · simpa only [S, ite_eq_left hi] using singleton_segments (fun _ : Fin 3 => (0 : Fin 2)) i
      · simp [S, hi, Set.ordConnected_empty])
    (fun i j hij => by
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
        simp [S, hi, hj]
      · simp [S, hi])
  refine le_antisymm ((norm_le_sum_abs _).trans (by norm_num)) ?_
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  norm_num [S, Fin.sum_univ_succ] at h ⊢
  exact h

-- Although many families are admissible, disjointness allows the sole nonzero coordinate
-- to be counted at most once. The singleton at 0 attains the bound.
example : sSup {r : ℝ | ∃ (n : ℕ) (S : Fin n → Finset (Fin 2)),
    0 < n ∧ (∀ i, (S i).Nonempty) ∧
    (∀ i, IsChain (· ≤ ·) (S i : Set (Fin 2)) ∧ (S i : Set (Fin 2)).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    r = Real.sqrt (∑ i, (∑ v ∈ S i, Finsupp.single (0 : Fin 2) (-3 : ℝ) v) ^ 2)} = 3 := by
  refine (fun (h : IsGreatest _ _) => h.isLUB.csSup_eq ⟨_, h.1⟩) ?_
  constructor
  · refine ⟨1, fun _ => {0}, by decide, by simp,
      singleton_segments (fun _ : Fin 1 => (0 : Fin 2)),
      fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
    rw [Fin.sum_univ_one, sum_singleton, Finsupp.single_eq_same, Real.sqrt_sq_eq_abs]
    norm_num
  · rintro r ⟨n, S, _, _, _, hD, rfl⟩
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    refine (test_le_sum_coord_sq (Finsupp.single (0 : Fin 2) (-3 : ℝ)) S hD ?_).trans ?_
    · intro i
      rw [sum_fin_two, sum_fin_two]
      by_cases h0 : 0 ∈ S i <;> norm_num [h0]
    · norm_num [Fin.sum_univ_two]

-- The sum of all coordinates is a bounded functional on the completion over ℕ:
-- one interval from zero to the largest supported coordinate captures the entire sum.
private def totalEval : SegmentVector ℕ →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ (fun _ : ℕ => LinearMap.id)).comp (ofFinsupp (V := ℕ)).symm.toLinearMap

private theorem totalEval_bound (x : SegmentVector ℕ) :
    ‖totalEval x‖ ≤ 1 * ‖(x : Completion (SegmentVector ℕ))‖ := by
  obtain ⟨u, rfl⟩ := (ofFinsupp (V := ℕ)).surjective x
  let s := Finset.Icc 0 (u.support.sup id)
  have hs : u.support ⊆ s := fun k hk => mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_sup (f := id) hk⟩
  have h := test_le_norm_sq u (fun _ : Fin 1 => s)
    (fun _ => ⟨fun a _ b _ _ => le_total a b,
      by simpa only [s, Finset.coe_Icc] using (Set.ordConnected_Icc : (Set.Icc 0 _ : Set ℕ).OrdConnected)⟩)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hsum : u.sum (fun _ z => z) = ∑ k ∈ s, u k := Finsupp.sum_of_support_subset u hs _ (by simp)
  simp only [Fin.sum_univ_one] at h
  simp only [totalEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Finsupp.lsum_apply, Real.norm_eq_abs, Completion.norm_coe, one_mul]
  change |u.sum (fun _ z => z)| ≤ ‖ofFinsupp u‖
  rw [hsum]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  simpa only [sq_abs] using h

private def totalFunctional : StrongDual ℝ (Completion (SegmentVector ℕ)) :=
  totalEval.extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℝ) (E := SegmentVector ℕ)).toLinearMap

private theorem totalFunctional_unit (n : ℕ) :
    totalFunctional (ofFinsupp (Finsupp.single n 1) : Completion (SegmentVector ℕ)) = 1 := by
  have h := LinearMap.extendOfNorm_eq (f := totalEval)
    (e := (Completion.toComplₗᵢ (𝕜 := ℝ) (E := SegmentVector ℕ)).toLinearMap)
    Completion.denseRange_coe ⟨1, totalEval_bound⟩ (ofFinsupp (Finsupp.single n 1))
  simpa [totalFunctional, totalEval, Finsupp.lsum_single] using h

-- A finite linear combination of coordinate evaluations vanishes on every sufficiently late unit
-- vector. Its distance from totalFunctional is therefore at least one, even after taking closure.
example : segmentCoordinateSpace ℕ ≠ ⊤ := by
  let A := Submodule.span ℝ (Set.range (coordinate (V := ℕ)))
  have hle : segmentCoordinateSpace ℕ ≤ A.topologicalClosure :=
    (segmentCoordinateSpace_le_iff (Submodule.isClosed_topologicalClosure A)).mpr
      fun n => A.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))
  intro htop
  have ht : totalFunctional ∈ A.topologicalClosure := hle (htop.symm ▸ Submodule.mem_top)
  have hc : totalFunctional ∈ closure (A : Set (StrongDual ℝ (Completion (SegmentVector ℕ)))) :=
    Submodule.topologicalClosure_coe A ▸ ht
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.mp hc 1 zero_lt_one
  have hfinite : ∃ N : ℕ, ∀ n ≥ N,
      f (ofFinsupp (Finsupp.single n 1) : Completion (SegmentVector ℕ)) = 0 := by
    clear hd
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact ⟨k + 1, fun n hn => by simp [(Nat.ne_of_lt hn).symm]⟩
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨M, hM⟩ := hg
      exact ⟨max N M, fun n hn => by
        simp [hN n ((le_max_left N M).trans hn), hM n ((le_max_right N M).trans hn)]⟩
    | smul a f _ hf =>
      obtain ⟨N, hN⟩ := hf
      exact ⟨N, fun n hn => by simp [hN n hn]⟩
  obtain ⟨N, hN⟩ := hfinite
  have hlo := (totalFunctional - f).unit_le_opNorm _ (le_of_eq (norm_embeddedUnit N))
  have : (1 : ℝ) ≤ dist totalFunctional f := by
    simpa [dist_eq_norm, totalFunctional_unit, hN N le_rfl] using hlo
  exact (not_lt_of_ge this) hd
