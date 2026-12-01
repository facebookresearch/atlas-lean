/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.NetworkProximity

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.NetworkProximity`

Verifies closest network proximity, diameter bounds, degree-matched z-score computation,
full-graph degeneracy, isomorphism invariance, and boundary controls (disconnected graph and
empty set) on concrete finite graphs.
-/

open SimpleGraph SimpleGraph.NetworkProximity

namespace MathlibExtTest.Combinatorics.SimpleGraph.NetworkProximity

/-- The four-vertex path graph `0 - 1 - 2 - 3`. -/
private def path4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private instance : DecidableRel path4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

private lemma path4_adj_01 : path4.Adj 0 1 := by left; decide
private lemma path4_adj_12 : path4.Adj 1 2 := by left; decide
private lemma path4_adj_23 : path4.Adj 2 3 := by left; decide

private lemma path4_connected : path4.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 (w : Fin 4) : path4.Reachable 0 w := by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact path4_adj_01.reachable
    · exact path4_adj_01.reachable.trans path4_adj_12.reachable
    · exact (path4_adj_01.reachable.trans path4_adj_12.reachable).trans path4_adj_23.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma path4_dist_ge_abs_diff {u v : Fin 4} (w : path4.Walk u v) :
    (Int.natAbs ((u.val : ℤ) - (v.val : ℤ))) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases hab with h | h <;> omega

private lemma path4_dist_eq (u v : Fin 4) :
    path4.dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  apply le_antisymm
  · fin_cases u <;> fin_cases v
    · simp
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_01 .nil)
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_01 (.cons path4_adj_12 .nil))
    · exact path4.dist_le
        (SimpleGraph.Walk.cons path4_adj_01 (.cons path4_adj_12 (.cons path4_adj_23 .nil)))
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_01.symm .nil)
    · simp
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_12 .nil)
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_12 (.cons path4_adj_23 .nil))
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_12.symm (.cons path4_adj_01.symm .nil))
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_12.symm .nil)
    · simp
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_23 .nil)
    · exact path4.dist_le
        (SimpleGraph.Walk.cons path4_adj_23.symm
          (.cons path4_adj_12.symm (.cons path4_adj_01.symm .nil)))
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_23.symm (.cons path4_adj_12.symm .nil))
    · exact path4.dist_le (SimpleGraph.Walk.cons path4_adj_23.symm .nil)
    · simp
  · obtain ⟨p, _, hp⟩ := path4_connected.exists_path_of_dist u v
    rw [← hp]
    exact path4_dist_ge_abs_diff p

private lemma path4_diam : path4.diam = 3 := by
  have hfin : path4.ediam ≠ ⊤ := path4.connected_iff_ediam_ne_top.mp path4_connected
  apply le_antisymm
  · rw [SimpleGraph.diam]
    refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun u v => ?_)
    rw [← (path4_connected u v).coe_dist_eq_edist, path4_dist_eq]
    norm_cast
    fin_cases u <;> fin_cases v <;> decide
  · have hle := path4.dist_le_diam hfin (u := 0) (v := 3)
    rw [path4_dist_eq] at hle
    simpa using hle

/-- Exact closest proximity on `P₄` between `{0, 1}` and `{2, 3}` is `3 / 2`. -/
example : closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3} = 3 / 2 := by
  have hv0 : vertexSetDist path4 0 ({2, 3} : Finset (Fin 4)) = 2 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨2, by simp, path4_dist_eq 0 2⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv1 : vertexSetDist path4 1 ({2, 3} : Finset (Fin 4)) = 1 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨2, by simp, path4_dist_eq 1 2⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv2 : vertexSetDist path4 2 ({0, 1} : Finset (Fin 4)) = 1 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 2 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv3 : vertexSetDist path4 3 ({0, 1} : Finset (Fin 4)) = 2 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 3 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  rw [closestProximity]
  have hsum1 :
      ∑ c ∈ ({0, 1} : Finset (Fin 4)), (vertexSetDist path4 c {2, 3} : ℝ) = 3 := by
    rw [Finset.sum_pair (by decide), hv0, hv1]
    norm_num
  have hsum2 :
      ∑ t ∈ ({2, 3} : Finset (Fin 4)), (vertexSetDist path4 t {0, 1} : ℝ) = 3 := by
    rw [Finset.sum_pair (by decide), hv2, hv3]
    norm_num
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hsum1, hsum2, hc1, hc2]
  norm_num

/-- The diameter bound `closestProximity G C T ≤ G.diam` is attained tightly by `{0}` and `{3}`
on `P₄`. -/
example :
    closestProximity path4 ({0} : Finset (Fin 4)) {3} = (path4.diam : ℝ) := by
  have h03 : vertexSetDist path4 0 ({3} : Finset (Fin 4)) = 3 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    simp [path4_dist_eq]
  have h30 : vertexSetDist path4 3 ({0} : Finset (Fin 4)) = 3 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    simp [path4_dist_eq]
  rw [closestProximity, path4_diam]
  simp [h03, h30]
  norm_num

/-- Exact closest proximity on `P₄` between `{0, 1}` and `{1, 3}` is `3 / 4`. -/
private lemma path4_prox_01_13 :
    closestProximity path4 ({0, 1} : Finset (Fin 4)) {1, 3} = 3 / 4 := by
  have hv0 : vertexSetDist path4 0 ({1, 3} : Finset (Fin 4)) = 1 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 0 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv1 : vertexSetDist path4 1 ({1, 3} : Finset (Fin 4)) = 0 :=
    vertexSetDist_eq_zero_of_mem path4 (by simp)
  have hv1' : vertexSetDist path4 1 ({0, 1} : Finset (Fin 4)) = 0 :=
    vertexSetDist_eq_zero_of_mem path4 (by simp)
  have hv3 : vertexSetDist path4 3 ({0, 1} : Finset (Fin 4)) = 2 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 3 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  rw [closestProximity]
  have hsum1 :
      ∑ c ∈ ({0, 1} : Finset (Fin 4)), (vertexSetDist path4 c {1, 3} : ℝ) = 1 := by
    rw [Finset.sum_pair (by decide), hv0, hv1]
    norm_num
  have hsum2 :
      ∑ t ∈ ({1, 3} : Finset (Fin 4)), (vertexSetDist path4 t {0, 1} : ℝ) = 2 := by
    rw [Finset.sum_pair (by decide), hv1', hv3]
    norm_num
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc2 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hsum1, hsum2, hc1, hc2]
  norm_num

private lemma path4_prox_01_23 :
    closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3} = 3 / 2 := by
  have hv0 : vertexSetDist path4 0 ({2, 3} : Finset (Fin 4)) = 2 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨2, by simp, path4_dist_eq 0 2⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv1 : vertexSetDist path4 1 ({2, 3} : Finset (Fin 4)) = 1 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨2, by simp, path4_dist_eq 1 2⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv2 : vertexSetDist path4 2 ({0, 1} : Finset (Fin 4)) = 1 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 2 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  have hv3 : vertexSetDist path4 3 ({0, 1} : Finset (Fin 4)) = 2 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, by simp, path4_dist_eq 3 1⟩)
    · rw [Finset.le_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [path4_dist_eq]
  rw [closestProximity]
  have hsum1 :
      ∑ c ∈ ({0, 1} : Finset (Fin 4)), (vertexSetDist path4 c {2, 3} : ℝ) = 3 := by
    rw [Finset.sum_pair (by decide), hv0, hv1]
    norm_num
  have hsum2 :
      ∑ t ∈ ({2, 3} : Finset (Fin 4)), (vertexSetDist path4 t {0, 1} : ℝ) = 3 := by
    rw [Finset.sum_pair (by decide), hv2, hv3]
    norm_num
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hsum1, hsum2, hc1, hc2]
  norm_num

/-- Non-vacuous degree-matched null sample on `P₄` where `C = T = {0, 1}` is significantly
proximal (`z < -1.5` and `p < 0.05`) under Zhou et al.'s default thresholds, whereas the
separated pair `({0, 1}, {2, 3})` is not proximal. -/
example :
    let draws : Fin 21 → Finset (Fin 4) × Finset (Fin 4) :=
      fun b => if b = 0 then ({0, 1}, {1, 3}) else ({0, 1}, {2, 3})
    IsDegreeMatchedSample path4 {0, 1} {0, 1} draws ∧
      IsProximal path4 {0, 1} {0, 1} draws ∧
      ¬ IsProximal path4 {0, 1} {2, 3} draws := by
  intro draws
  have hdeg13 : HasSameDegreeMultiset path4 {0, 1} {1, 3} := by
    unfold HasSameDegreeMultiset
    decide
  have hdeg23 : HasSameDegreeMultiset path4 {0, 1} {2, 3} := by
    unfold HasSameDegreeMultiset
    decide
  have hmatch : IsDegreeMatchedSample path4 {0, 1} {0, 1} draws := by
    intro b
    dsimp only [draws]
    split_ifs
    · exact ⟨HasSameDegreeMultiset.refl path4 {0, 1}, hdeg13⟩
    · exact ⟨HasSameDegreeMultiset.refl path4 {0, 1}, hdeg23⟩
  refine ⟨hmatch, ?_, ?_⟩
  · have hval (b : Fin 21) :
        closestProximity path4 (draws b).1 (draws b).2 = if b = 0 then (3 / 4 : ℝ) else 3 / 2 := by
      dsimp only [draws]
      split_ifs <;> simp [path4_prox_01_13, path4_prox_01_23]
    have hmean : nullProximityMean path4 draws = 41 / 28 := by
      unfold nullProximityMean
      simp_rw [hval]
      rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
      simp
      norm_num
    have hvar :
        (∑ b : Fin 21,
            (closestProximity path4 (draws b).1 (draws b).2 - nullProximityMean path4 draws) ^ 2) /
          ((21 : ℕ) : ℝ) = 5 / 196 := by
      have hterm (b : Fin 21) :
          (closestProximity path4 (draws b).1 (draws b).2 - nullProximityMean path4 draws) ^ 2 =
            if b = 0 then ((3 / 4 : ℝ) - 41 / 28) ^ 2 else ((3 / 2 : ℝ) - 41 / 28) ^ 2 := by
        rw [hval, hmean]
        split_ifs <;> rfl
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
      simp
      norm_num
    have hσ_eq : nullProximityStd path4 draws = Real.sqrt (5 / 196) := by
      rw [nullProximityStd, hvar]
    have hσ_pos : 0 < nullProximityStd path4 draws := by
      rw [hσ_eq]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hσ_lt : nullProximityStd path4 draws < 1 / 2 := by
      rw [hσ_eq, Real.sqrt_lt' (by norm_num)]
      norm_num
    have hz_eq :
        proximityZScore path4 {0, 1} {0, 1} draws =
          some ((0 - (41 / 28 : ℝ)) / nullProximityStd path4 draws) := by
      dsimp only [proximityZScore]
      rw [ite_eq_left hσ_pos, closestProximity_self, hmean]
    have hz_lt : (0 - (41 / 28 : ℝ)) / nullProximityStd path4 draws < -3 / 2 := by
      rw [div_lt_iff₀ hσ_pos]
      linarith
    have hp_eq : empiricalPValue path4 {0, 1} {0, 1} draws = 0 := by
      unfold empiricalPValue
      have hemp :
          (Finset.univ.filter fun b : Fin 21 =>
            closestProximity path4 (draws b).1 (draws b).2 ≤
              closestProximity path4 {0, 1} {0, 1}) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le, closestProximity_self, hval]
        split_ifs <;> norm_num
      rw [hemp]
      simp
    exact ⟨(0 - (41 / 28 : ℝ)) / nullProximityStd path4 draws, hz_eq, hz_lt, by
      rw [hp_eq]
      norm_num⟩
  · rintro ⟨_, _, _, hp⟩
    have hval (b : Fin 21) :
        closestProximity path4 (draws b).1 (draws b).2 ≤
          closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3} := by
      dsimp only [draws]
      split_ifs <;> simp [path4_prox_01_13, path4_prox_01_23]
      norm_num
    have hall :
        (Finset.univ.filter fun b : Fin 21 =>
          closestProximity path4 (draws b).1 (draws b).2 ≤
            closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3}) = Finset.univ := by
      ext b
      simp [hval b]
    have hp1 : empiricalPValue path4 {0, 1} {2, 3} draws = 1 := by
      unfold empiricalPValue
      rw [hall]
      simp
    linarith

/-- Full-graph degeneracy: when `C = T = univ` on `P₄`, any degree-matched sample has zero
standard deviation, undefined z-score (`none`), and is never proximal. -/
example (draws : Fin 5 → Finset (Fin 4) × Finset (Fin 4))
    (hmatch : IsDegreeMatchedSample path4 Finset.univ Finset.univ draws) :
    proximityZScore path4 Finset.univ Finset.univ draws = none ∧
      ¬ IsProximal path4 Finset.univ Finset.univ draws :=
  ⟨(proximityZScore_univ_eq_none hmatch).2.2, not_isProximal_univ hmatch _ _⟩

/-- Negative control for connectedness: on the disconnected edgeless graph `⊥` on `Fin 2`,
`{0} ≠ {1}` are both nonempty yet `closestProximity ⊥ {0} {1} = 0`, showing why `G.Connected` is
required in `closestProximity_eq_zero_iff`. -/
example :
    ({0} : Finset (Fin 2)) ≠ {1} ∧
      closestProximity (⊥ : SimpleGraph (Fin 2)) {0} {1} = 0 := by
  refine ⟨by decide, ?_⟩
  have h01 : vertexSetDist (⊥ : SimpleGraph (Fin 2)) 0 {1} = 0 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    simp [SimpleGraph.dist_bot]
  have h10 : vertexSetDist (⊥ : SimpleGraph (Fin 2)) 1 {0} = 0 := by
    rw [vertexSetDist_of_nonempty _ _ (by simp)]
    simp [SimpleGraph.dist_bot]
  simp [closestProximity, h01, h10]

/-- Negative control for nonemptiness: with `C = ∅` and `T = {0}`, `closestProximity` takes the
junk value `0` even though `∅ ≠ {0}`, showing why `C.Nonempty` and `T.Nonempty` are required in
`closestProximity_eq_zero_iff`. -/
example : closestProximity path4 ∅ ({0} : Finset (Fin 4)) = 0 := by
  simp [closestProximity]

/-- Graph isomorphism invariance: reversing `P₄` (`0 ↔ 3`, `1 ↔ 2`) preserves `closestProximity`. -/
example :
    let rev : path4 ≃g path4 :=
      { toFun := fun i => ⟨3 - i.val, by omega⟩
        invFun := fun i => ⟨3 - i.val, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega
        map_rel_iff' := by
          intro a b
          simp only [Equiv.coe_fn_mk, path4]
          omega }
    closestProximity path4
        (({0, 1} : Finset (Fin 4)).map rev.toEquiv.toEmbedding)
        (({2, 3} : Finset (Fin 4)).map rev.toEquiv.toEmbedding) =
      closestProximity path4 {0, 1} {2, 3} := by
  intro rev
  exact closestProximity_map_iso rev {0, 1} {2, 3}

/-- Non-vacuous check of `closestProximity_eq_zero_iff` and `closestProximity_le_diam` on `P₄`. -/
example :
    (closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3} = 0 ↔
      ({0, 1} : Finset (Fin 4)) = {2, 3}) ∧
    closestProximity path4 ({0, 1} : Finset (Fin 4)) {2, 3} ≤ (path4.diam : ℝ) :=
  ⟨closestProximity_eq_zero_iff path4_connected (by simp) (by simp),
    closestProximity_le_diam path4_connected _ _⟩

end MathlibExtTest.Combinatorics.SimpleGraph.NetworkProximity
