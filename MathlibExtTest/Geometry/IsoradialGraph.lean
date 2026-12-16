/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.IsoradialGraph
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity

/-!
# Tests for isoradial graphs

The hypotheses of `IsIsoradial` are satisfiable and not vacuous.

* The cycle on the four corners `±1 ± i` of a square is `√2`-isoradial. Its only bounded face is
  the open square, which is inscribed in the circle of radius `√2` about `0` (`isIsoradial_sq`),
  and it is not `1`-isoradial (`not_isIsoradial_one`). The half-angle of each edge is `π / 4`, the
  value for the square grid. It is straight-line planar for `SimpleGraph.IsPlanar`.
* Two such squares that share an edge, with centers `0` and `2`, are `√2`-isoradial with two dual
  faces (`isIsoradial_sq2`). The shared edge has a rhombus (`hasRhombus_1_4`), the bounded-angles
  condition holds with `η = π / 4` (`hasBoundedAngles_sq2`), and `IsIsoradial.rhombus` and
  `HasBoundedAngles.diagonals_ge` apply to it (`rhombus_sq2`, `diagonals_sq2`).
* The clauses of `IsPlaneStraightGraph` are needed. The graph with no edges on all of `ℂ`, drawn
  by the identity, has no faces and would be isoradial without local finiteness
  (`not_isIsoradial_bot`), and the square with both diagonals is not plane straight, as the
  diagonals cross at a point that is not a vertex (`not_isPlaneStraightGraph_sqd`).
-/

namespace MathlibExtTest.Geometry.IsoradialGraph

open MathlibExt.Geometry.IsoradialGraph Set Metric

private def K : Set ℂ := {w | |w.re| ≤ 1 ∧ |w.im| ≤ 1}
private def O : Set ℂ := {w | |w.re| < 1 ∧ |w.im| < 1}
private def bd : Set ℂ := K \ O

private theorem mem_K {w : ℂ} : w ∈ K ↔ |w.re| ≤ 1 ∧ |w.im| ≤ 1 := Iff.rfl
private theorem mem_O {w : ℂ} : w ∈ O ↔ |w.re| < 1 ∧ |w.im| < 1 := Iff.rfl

private theorem convex_K : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [mem_K] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_le] at hx1 hx2 hy1 hy2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor
  · rw [abs_le]; constructor <;> nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
  · rw [abs_le]; constructor <;> nlinarith [hx2.1, hx2.2, hy2.1, hy2.2]

private theorem isClosed_K : IsClosed K := by
  have h1 : IsClosed {w : ℂ | |w.re| ≤ 1} :=
    isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
  have h2 : IsClosed {w : ℂ | |w.im| ≤ 1} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter h2

private theorem isOpen_O : IsOpen O := by
  have h1 : IsOpen {w : ℂ | |w.re| < 1} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have h2 : IsOpen {w : ℂ | |w.im| < 1} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter h2

private theorem convex_O : Convex ℝ O := by
  intro x hx y hy a b ha hb hab
  rw [mem_O] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_lt] at hx1 hx2 hy1 hy2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this
    simp only [zero_mul, zero_add, one_mul]
    rw [abs_lt, abs_lt]
    exact ⟨hy1, hy2⟩
  · constructor
    · rw [abs_lt]; constructor <;> nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
    · rw [abs_lt]; constructor <;> nlinarith [hx2.1, hx2.2, hy2.1, hy2.2]

private theorem O_subset_K : O ⊆ K := fun _ hw => ⟨hw.1.le, hw.2.le⟩

private theorem zero_mem_O : (0 : ℂ) ∈ O := by simp [mem_O]


private def pts : Fin 4 → ℂ := ![⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩]

private def sq : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => j = i + 1

private theorem sq_adj {i j : Fin 4} : sq.Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [sq, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> (rintro rfl; revert h; decide +revert)

private theorem exists_edge {e : Sym2 (Fin 4)} (he : e ∈ sq.edgeSet) :
    ∃ k : Fin 4, e = s(k, k + 1) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, sq_adj] at he
    rcases he with h | h
    · exact ⟨a, by rw [h]⟩
    · exact ⟨b, by rw [h, Sym2.eq_swap]⟩

private theorem edge_mem (k : Fin 4) : s(k, k + 1) ∈ sq.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, sq_adj]
  exact Or.inl rfl

private theorem mem_segment_coords {p q w : ℂ} :
    w ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      w.re = p.re + t * (q.re - p.re) ∧ w.im = p.im + t * (q.im - p.im) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp, by simp⟩
  · rintro ⟨t, h0, h1, hr, hi⟩
    exact ⟨t, ⟨h0, h1⟩, Complex.ext (by simpa using hr.symm) (by simpa using hi.symm)⟩

private def side : Fin 4 → Set ℂ
  | 0 => {w | w.im = 1 ∧ |w.re| ≤ 1}
  | 1 => {w | w.re = -1 ∧ |w.im| ≤ 1}
  | 2 => {w | w.im = -1 ∧ |w.re| ≤ 1}
  | 3 => {w | w.re = 1 ∧ |w.im| ≤ 1}

private theorem edgeSegment_eq (k : Fin 4) : edgeSegment pts s(k, k + 1) = side k := by
  rw [edgeSegment_mk]
  ext w
  rw [mem_segment_coords]
  fin_cases k
  · simp only [pts, side, Fin.zero_eta, Fin.isValue, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨t, h0, h1, hr, hi⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hi, h1, h2⟩
      exact ⟨(1 - w.re) / 2, by linarith, by linarith, by ring, by rw [hi]; ring⟩
  · simp only [pts, side, Fin.mk_one, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨t, h0, h1, hr, hi⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hr, h1, h2⟩
      exact ⟨(1 - w.im) / 2, by linarith, by linarith, by rw [hr]; ring, by ring⟩
  · simp only [pts, side, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Matrix.cons_val,
      mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨t, h0, h1, hr, hi⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hi, h1, h2⟩
      exact ⟨(w.re + 1) / 2, by linarith, by linarith, by ring, by rw [hi]; ring⟩
  · simp only [pts, side, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Matrix.cons_val,
      mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨t, h0, h1, hr, hi⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hr, h1, h2⟩
      exact ⟨(w.im + 1) / 2, by linarith, by linarith, by rw [hr]; ring, by ring⟩

private theorem mem_bd {w : ℂ} : w ∈ bd ↔ (|w.re| ≤ 1 ∧ |w.im| ≤ 1) ∧ ¬(|w.re| < 1 ∧ |w.im| < 1) :=
  Iff.rfl

private theorem side_subset_bd (k : Fin 4) : side k ⊆ bd := by
  intro w hw
  rw [mem_bd]
  fin_cases k <;> simp only [side, mem_ofPred_eq] at hw <;> obtain ⟨h1, h2⟩ := hw
  · rw [h1]; simp [h2]
  · rw [h1]; simp [h2]
  · rw [h1]; simp [h2]
  · rw [h1]; simp [h2]

private theorem bd_subset_iUnion_side : bd ⊆ ⋃ k, side k := by
  intro w hw
  rw [mem_bd] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  rw [not_and_or, not_lt, not_lt] at h3
  rw [mem_iUnion]
  rcases h3 with h3 | h3
  · have h4 : |w.re| = 1 := le_antisymm h1 h3
    rcases abs_eq (zero_le_one) |>.mp h4 with h5 | h5
    · exact ⟨3, h5, h2⟩
    · exact ⟨1, h5, h2⟩
  · have h4 : |w.im| = 1 := le_antisymm h2 h3
    rcases abs_eq (zero_le_one) |>.mp h4 with h5 | h5
    · exact ⟨0, h5, h1⟩
    · exact ⟨2, h5, h1⟩

private theorem pts_mem_side (k : Fin 4) : pts k ∈ side k := by
  fin_cases k <;> simp [pts, side]

private theorem drawing_eq : drawing sq pts = bd := by
  have hU : (⋃ e ∈ sq.edgeSet, edgeSegment pts e) = ⋃ k, side k := by
    ext w
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hw⟩
      obtain ⟨k, rfl⟩ := exists_edge he
      exact ⟨k, by rwa [edgeSegment_eq] at hw⟩
    · rintro ⟨k, hw⟩
      exact ⟨s(k, k + 1), edge_mem k, by rwa [edgeSegment_eq]⟩
  have hR : range pts ⊆ ⋃ k, side k := by
    rintro _ ⟨k, rfl⟩
    exact mem_iUnion.mpr ⟨k, pts_mem_side k⟩
  rw [drawing, hU, union_eq_self_of_subset_left hR]
  exact Subset.antisymm (iUnion_subset side_subset_bd) bd_subset_iUnion_side

private theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private theorem pts_injective : Function.Injective pts := by
  intro i j h
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp [pts, Complex.ext_iff] at h; norm_num at h)

private theorem isPlaneStraightGraph : IsPlaneStraightGraph sq pts := by
  refine ⟨pts_injective, ?_, ?_, fun K _ => ⟨Set.toFinite _, Set.toFinite _⟩⟩
  · rintro e he e' he' hne p ⟨hp, hp'⟩
    obtain ⟨k, rfl⟩ := exists_edge he
    obtain ⟨k', rfl⟩ := exists_edge he'
    rw [edgeSegment_eq] at hp hp'
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k' with rfl | rfl | rfl | rfl
    all_goals simp only [side, mem_ofPred_eq, abs_le] at hp hp'
    all_goals first
      | exact absurd rfl hne
      | (exfalso; linarith)
      | (refine ⟨0, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts] <;> linarith)
      | (refine ⟨1, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts] <;> linarith)
      | (refine ⟨2, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts] <;> linarith)
      | (refine ⟨3, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts] <;> linarith)
  · intro e he w hw hmem
    obtain ⟨k, rfl⟩ := exists_edge he
    rw [edgeSegment_eq] at hmem
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases w with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; apply hw; simp; done)
      | (exfalso; simp [pts, side] at hmem; norm_num at hmem)

-- A plane straight graph is straight-line planar in the sense of `SimpleGraph.IsPlanar`.
example : sq.IsPlanar := isPlaneStraightGraph.isPlanar

private theorem zero_mem_K : (0 : ℂ) ∈ K := by simp [mem_K]

private theorem mem_compl_bd {w : ℂ} : w ∈ bdᶜ ↔ w ∈ O ∨ w ∉ K := by
  simp only [bd, mem_compl_iff, mem_sdiff, not_and, not_not]
  constructor
  · intro h
    by_cases hK : w ∈ K
    · exact Or.inl (h hK)
    · exact Or.inr hK
  · rintro (h | h) hK
    · exact h
    · exact absurd hK h

private theorem component_O {x : ℂ} (hx : x ∈ O) : connectedComponentIn bdᶜ x = O := by
  have hOU : O ⊆ bdᶜ := fun w hw hb => hb.2 hw
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := bdᶜ) (x := x)
    refine hC.subset_of_closure_inter_subset isOpen_O ⟨x, mem_connectedComponentIn (hOU hx), hx⟩ ?_
    rintro w ⟨hw1, hw2⟩
    have hwK : w ∈ K := closure_minimal O_subset_K isClosed_K hw1
    have hwU : w ∈ bdᶜ := connectedComponentIn_subset _ _ hw2
    by_contra hwO
    exact hwU ⟨hwK, hwO⟩
  · exact convex_O.isPreconnected.subset_connectedComponentIn hx hOU

private theorem not_bounded_of_not_mem_K {x : ℂ} (hx : x ∉ K) :
    ¬ Bornology.IsBounded (connectedComponentIn bdᶜ x) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem_K)
  let R : Set ℂ := (fun t : ℝ => t • x) '' Ici 1
  have hRpc : IsPreconnected R :=
    isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
  have hRU : R ⊆ bdᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hb
    apply hx
    have ht1 : 1 ≤ t := ht
    have ht0 : 0 < t := by linarith
    have := convex_K.smul_mem_of_zero_mem zero_mem_K hb.1
      (t := t⁻¹) ⟨(inv_pos.mpr ht0).le, inv_le_one_of_one_le₀ ht1⟩
    simpa [smul_smul, ht0.ne'] using this
  have hxR : x ∈ R := ⟨1, mem_Ici.mpr le_rfl, one_smul ℝ x⟩
  have hRsub := hRpc.subset_connectedComponentIn hxR hRU
  intro hbdd
  have hRb : Bornology.IsBounded R := hbdd.subset hRsub
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hRb
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set t := max 1 ((C + 1) / ‖x‖) with ht
  have h1 : 1 ≤ t := le_max_left _ _
  have h2 := hC (t • x) ⟨t, h1, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
  have h3 : (C + 1) / ‖x‖ ≤ t := le_max_right _ _
  have h4 : C + 1 ≤ t * ‖x‖ := by rwa [div_le_iff₀ hxn] at h3
  linarith

private theorem eq_O_of_bounded {F : Set ℂ} (hF : F ∈ faces sq pts) (hb : Bornology.IsBounded F) :
    F = O := by
  obtain ⟨x, hx, rfl⟩ := hF
  rw [drawing_eq] at hx hb ⊢
  rcases mem_compl_bd.mp hx with h | h
  · exact component_O h
  · exact absurd hb (not_bounded_of_not_mem_K h)

private theorem isBounded_O : Bornology.IsBounded O := by
  refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 2)).subset ?_
  intro w hw
  rw [mem_O] at hw
  rw [mem_ball_zero_iff]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ < 2 := by linarith [hw.1, hw.2]

private theorem O_mem_faces : O ∈ faces sq pts := by
  refine ⟨0, ?_, ?_⟩
  · rw [drawing_eq]; exact mem_compl_bd.mpr (Or.inl zero_mem_O)
  · rw [drawing_eq, component_O zero_mem_O]

private theorem dualFaces_eq : dualFaces sq pts = {O} := by
  ext F
  simp only [dualFaces, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hb | hinf⟩
    · exact eq_O_of_bounded hF hb
    · exact absurd hinf (not_infinite_iff_finite.mpr inferInstance)
  · rintro rfl
    exact ⟨O_mem_faces, Or.inl isBounded_O⟩

private theorem interior_K : interior K = O := by
  have hK : K = (Complex.re ⁻¹' Icc (-1) 1) ∩ (Complex.im ⁻¹' Icc (-1) 1) := by
    ext w; simp [K, abs_le]
  rw [hK, interior_inter,
    ← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← Complex.isOpenMap_im.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Icc]
  ext w
  simp [O, abs_lt]

private theorem pts_mem_K (k : Fin 4) : pts k ∈ K := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [pts, mem_K]

private theorem convexHull_pts : convexHull ℝ (range pts) = K := by
  apply Subset.antisymm
  · exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact pts_mem_K k) convex_K
  · intro w hw
    rw [mem_K] at hw
    obtain ⟨h1, h2⟩ := hw
    have e0 := edgeSegment_eq 0
    have e2 := edgeSegment_eq 2
    rw [edgeSegment_mk] at e0 e2
    have ht : (⟨w.re, 1⟩ : ℂ) ∈ convexHull ℝ (range pts) := by
      have : (⟨w.re, 1⟩ : ℂ) ∈ segment ℝ (pts 0) (pts (0 + 1)) := by
        rw [e0]; simp [side, h1]
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) this
    have hb : (⟨w.re, -1⟩ : ℂ) ∈ convexHull ℝ (range pts) := by
      have : (⟨w.re, -1⟩ : ℂ) ∈ segment ℝ (pts 2) (pts (2 + 1)) := by
        rw [e2]; simp [side, h1]
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) this
    refine (convex_convexHull ℝ _).segment_subset ht hb ?_
    rw [abs_le] at h2
    refine ⟨(1 + w.im) / 2, (1 - w.im) / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext <;> simp <;> nlinarith

private theorem pts_mem_frontier_O (k : Fin 4) : pts k ∈ frontier O := by
  have hcl : closure (interior K) = closure K :=
    convex_K.closure_interior_eq_closure_of_nonempty_interior
      (by rw [interior_K]; exact ⟨0, zero_mem_O⟩)
  rw [interior_K, isClosed_K.closure_eq] at hcl
  rw [frontier, isOpen_O.interior_eq]
  refine ⟨?_, ?_⟩
  · rw [hcl]; exact pts_mem_K k
  · rw [mem_O]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [pts]

private theorem faceCorners_O : faceCorners pts O = range pts := by
  apply Subset.antisymm inter_subset_left
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k, rfl⟩, pts_mem_frontier_O k⟩

private theorem isInscribedAt_O : IsInscribedAt pts (Real.sqrt 2) 0 O := by
  refine ⟨zero_mem_O, ?_, ?_⟩
  · rw [faceCorners_O]
    rintro _ ⟨k, rfl⟩
    rw [mem_sphere, dist_zero_right]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [pts, Complex.norm_def, Complex.normSq_apply] <;> norm_num
  · rw [faceCorners_O, convexHull_pts, interior_K]

private theorem isIsoradial_sq : IsIsoradial (Real.sqrt 2) sq pts := by
  refine ⟨by positivity, isPlaneStraightGraph, ?_⟩
  rw [dualFaces_eq]
  rintro F rfl
  exact ⟨0, isInscribedAt_O⟩

private theorem O_mem_dualFaces : O ∈ dualFaces sq pts := by
  rw [dualFaces_eq]; exact mem_singleton O

example : faceCenter pts (Real.sqrt 2) O = 0 := isInscribedAt_O.faceCenter_eq

private theorem halfAngle_square : halfAngle (Real.sqrt 2) (pts 0) (pts 1) = Real.pi / 4 := by
  have h2 : ‖pts 1 - pts 0‖ = 2 := by
    simp [pts, Complex.norm_def, Complex.normSq_apply]
    norm_num
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : 2 / (2 * Real.sqrt 2) = Real.sqrt 2 / 2 := by
    field_simp
    linarith
  rw [halfAngle, h2, this, ← Real.cos_pi_div_four,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

example : dist (diamondPoint (Real.sqrt 2) sq pts (Sum.inl 0))
    (diamondPoint (Real.sqrt 2) sq pts (Sum.inr ⟨O, O_mem_dualFaces⟩)) = Real.sqrt 2 :=
  isIsoradial_sq.dist_diamondPoint (v := 0) (F := ⟨O, O_mem_dualFaces⟩) (pts_mem_frontier_O 0)

private theorem not_isIsoradial_one : ¬ IsIsoradial 1 sq pts := by
  rintro ⟨-, -, h⟩
  obtain ⟨c, -, hc, -⟩ := h O O_mem_dualFaces
  have hd : ∀ k, dist (pts k) c = 1 := fun k =>
    mem_sphere.mp (hc ⟨⟨k, rfl⟩, pts_mem_frontier_O k⟩)
  have sq_eq : ∀ k, ((pts k).re - c.re) ^ 2 + ((pts k).im - c.im) ^ 2 = 1 := by
    intro k
    have := hd k
    rw [Complex.dist_eq_re_im] at this
    have h1 := Real.sq_sqrt
      (show 0 ≤ ((pts k).re - c.re) ^ 2 + ((pts k).im - c.im) ^ 2 by positivity)
    rw [this] at h1
    linarith
  have e0 := sq_eq 0
  have e2 := sq_eq 2
  simp [pts] at e0 e2
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

-- Local finiteness matters: the graph with no edges on all of `ℂ`, drawn by the identity, has a
-- drawing with no faces, and is not plane straight: a compact set holds infinitely many vertices.
private theorem not_isIsoradial_bot (δ : ℝ) : ¬ IsIsoradial δ (⊥ : SimpleGraph ℂ) id := by
  rintro ⟨-, ⟨-, -, -, hfin⟩, -⟩
  have hfin' := (hfin _ (isCompact_closedBall (0 : ℂ) 1)).1
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (((((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ)) ?_ ?_ hfin'
  · intro n m h
    have h1 := Complex.ofReal_injective h
    have h2 : (n : ℝ) + 1 = (m : ℝ) + 1 := inv_injective h1
    exact_mod_cast add_right_cancel h2
  · intro n
    rw [mem_ofPred_eq, id, mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

-- The square with both diagonals is not plane straight: the diagonals cross at `0`, which is not
-- a vertex.
private def sqd : SimpleGraph (Fin 4) := sq ⊔ SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}

private theorem not_isPlaneStraightGraph_sqd : ¬ IsPlaneStraightGraph sqd pts := by
  intro h
  have e1 : s((0 : Fin 4), 2) ∈ sqd.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]; simp [sqd, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  have e2 : s((1 : Fin 4), 3) ∈ sqd.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]; simp [sqd, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  have h1 : (0 : ℂ) ∈ edgeSegment pts s((0 : Fin 4), 2) := by
    rw [edgeSegment_mk, mem_segment_coords]
    exact ⟨1 / 2, by norm_num, by norm_num, by simp [pts]; norm_num, by simp [pts]; norm_num⟩
  have h2 : (0 : ℂ) ∈ edgeSegment pts s((1 : Fin 4), 3) := by
    rw [edgeSegment_mk, mem_segment_coords]
    exact ⟨1 / 2, by norm_num, by norm_num, by simp [pts]; norm_num, by simp [pts]; norm_num⟩
  obtain ⟨w, hw1, hw2, -⟩ := h.2.1 _ e1 _ e2 (by decide) 0 ⟨h1, h2⟩
  simp only [Sym2.mem_iff] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> revert h <;> decide

/-! ### Two squares sharing an edge -/


private theorem seg_horiz {a b y : ℝ} (hab : a < b) :
    segment ℝ (⟨a, y⟩ : ℂ) ⟨b, y⟩ = {w | w.im = y ∧ a ≤ w.re ∧ w.re ≤ b} := by
  ext w
  rw [mem_segment_coords]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, h0, h1, hr, hi⟩
    refine ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hi, h1, h2⟩
    have hba : 0 < b - a := by linarith
    refine ⟨(w.re - a) / (b - a), div_nonneg (by linarith) hba.le, ?_, ?_, by rw [hi]; ring⟩
    · rw [div_le_one hba]; linarith
    · field_simp; ring

private theorem seg_vert {a b x : ℝ} (hab : a < b) :
    segment ℝ (⟨x, a⟩ : ℂ) ⟨x, b⟩ = {w | w.re = x ∧ a ≤ w.im ∧ w.im ≤ b} := by
  ext w
  rw [mem_segment_coords]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, h0, h1, hr, hi⟩
    refine ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hr, h1, h2⟩
    have hba : 0 < b - a := by linarith
    refine ⟨(w.im - a) / (b - a), div_nonneg (by linarith) hba.le, ?_, by rw [hr]; ring, ?_⟩
    · rw [div_le_one hba]; linarith
    · field_simp; ring

private def pts2 : Fin 6 → ℂ := ![⟨3, 1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨3, -1⟩]

private def sq2 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun i j => j = i + 1) ⊔ SimpleGraph.fromEdgeSet {s(1, 4)}

private theorem fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private theorem sq2_adj {i j : Fin 6} :
    sq2.Adj i j ↔ j = i + 1 ∨ i = j + 1 ∨ s(i, j) = s(1, 4) := by
  rw [sq2, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromEdgeSet_adj]
  simp only [mem_singleton_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rcases ‹_ ∨ _› with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · refine Or.inl ⟨?_, Or.inl h⟩
      rintro rfl; revert h; decide +revert
    · refine Or.inl ⟨?_, Or.inr h⟩
      rintro rfl; revert h; decide +revert
    · refine Or.inr ⟨h, ?_⟩
      rintro rfl; revert h; decide +revert

private def Kc (a : ℝ) : Set ℂ := {w | |w.re - a| ≤ 1 ∧ |w.im| ≤ 1}
private def Oc (a : ℝ) : Set ℂ := {w | |w.re - a| < 1 ∧ |w.im| < 1}
private def Rc : Set ℂ := {w | -1 ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ 1}

private def side2 : Fin 6 → Set ℂ
  | 0 => {w | w.im = 1 ∧ 1 ≤ w.re ∧ w.re ≤ 3}
  | 1 => {w | w.im = 1 ∧ -1 ≤ w.re ∧ w.re ≤ 1}
  | 2 => {w | w.re = -1 ∧ -1 ≤ w.im ∧ w.im ≤ 1}
  | 3 => {w | w.im = -1 ∧ -1 ≤ w.re ∧ w.re ≤ 1}
  | 4 => {w | w.im = -1 ∧ 1 ≤ w.re ∧ w.re ≤ 3}
  | 5 => {w | w.re = 3 ∧ -1 ≤ w.im ∧ w.im ≤ 1}

private def mid : Set ℂ := {w | w.re = 1 ∧ -1 ≤ w.im ∧ w.im ≤ 1}

private theorem edgeSegment_cycle (k : Fin 6) : edgeSegment pts2 s(k, k + 1) = side2 k := by
  rw [edgeSegment_mk]
  fin_cases k <;>
    simp only [pts2, side2, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceAdd,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [segment_symm, seg_horiz (by norm_num)]
  · rw [segment_symm, seg_horiz (by norm_num)]
  · rw [segment_symm, seg_vert (by norm_num)]
  · rw [seg_horiz (by norm_num)]
  · rw [seg_horiz (by norm_num)]
  · rw [seg_vert (by norm_num)]

private theorem edgeSegment_mid : edgeSegment pts2 s(1, 4) = mid := by
  rw [edgeSegment_mk]
  simp only [pts2, mid, Matrix.cons_val_one, Matrix.cons_val]
  rw [segment_symm, seg_vert (by norm_num)]

private theorem edge_cases {e : Sym2 (Fin 6)} (he : e ∈ sq2.edgeSet) :
    (∃ k : Fin 6, e = s(k, k + 1)) ∨ e = s(1, 4) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, sq2_adj] at he
    rcases he with h | h | h
    · exact Or.inl ⟨a, by rw [h]⟩
    · exact Or.inl ⟨b, by rw [h, Sym2.eq_swap]⟩
    · exact Or.inr h

private theorem cycle_edge_mem (k : Fin 6) : s(k, k + 1) ∈ sq2.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, sq2_adj]; exact Or.inl rfl

private theorem mid_edge_mem : s((1 : Fin 6), 4) ∈ sq2.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, sq2_adj]; exact Or.inr (Or.inr rfl)

private theorem pts2_mem_side (k : Fin 6) : pts2 k ∈ side2 k := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pts2, side2]

private theorem drawing_sub (w : ℂ) (hw : w ∈ (⋃ k, side2 k) ∪ mid) :
    w ∈ Rc ∧ w ∉ Oc 0 ∧ w ∉ Oc 2 := by
  have key : (-1 ≤ w.re ∧ w.re ≤ 3) → (-1 ≤ w.im ∧ w.im ≤ 1) →
      (w.im = 1 ∨ w.im = -1 ∨ w.re = -1 ∨ w.re = 1 ∨ w.re = 3) →
      w ∈ Rc ∧ w ∉ Oc 0 ∧ w ∉ Oc 2 := by
    intro hr him hb
    refine ⟨⟨hr.1, hr.2, abs_le.mpr ⟨him.1, him.2⟩⟩, ?_, ?_⟩
    all_goals
      rintro ⟨h1, h2⟩
      rw [abs_lt] at h1 h2
      rcases hb with h | h | h | h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases hw with hw | hw
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [side2, mem_ofPred_eq] at hk <;> obtain ⟨h1, h2, h3⟩ := hk <;>
      refine key ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> first | linarith | simp [h1]
  · obtain ⟨h1, h2, h3⟩ := hw
    exact key ⟨by linarith, by linarith⟩ ⟨h2, h3⟩ (by simp [h1])

private theorem drawing_sup (w : ℂ) (hw : w ∈ Rc) (h0 : w ∉ Oc 0) (h2 : w ∉ Oc 2) :
    w ∈ (⋃ k, side2 k) ∪ mid := by
  obtain ⟨hr1, hr2, him⟩ := hw
  rw [abs_le] at him
  by_cases hi : |w.im| < 1
  · have a0 : ¬ |w.re - 0| < 1 := fun h => h0 ⟨h, hi⟩
    have a2 : ¬ |w.re - 2| < 1 := fun h => h2 ⟨h, hi⟩
    rw [not_lt] at a0 a2
    rcases le_abs'.mp a0 with ha | ha <;> rcases le_abs'.mp a2 with hb | hb
    · exact Or.inl (mem_iUnion.mpr
        ⟨2, by simp only [side2, mem_ofPred_eq]; exact ⟨by linarith, him⟩⟩)
    · exact absurd hb (by linarith)
    · exact Or.inr ⟨by linarith, him⟩
    · exact Or.inl (mem_iUnion.mpr
        ⟨5, by simp only [side2, mem_ofPred_eq]; exact ⟨by linarith, him⟩⟩)
  · have hi1 : |w.im| = 1 := le_antisymm (abs_le.mpr him) (not_lt.mp hi)
    rcases abs_eq (zero_le_one' ℝ) |>.mp hi1 with h | h
    · rcases le_total w.re 1 with hh | hh
      · exact Or.inl (mem_iUnion.mpr ⟨1, by simp only [side2, mem_ofPred_eq]; exact ⟨h, hr1, hh⟩⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨0, by simp only [side2, mem_ofPred_eq]; exact ⟨h, hh, hr2⟩⟩)
    · rcases le_total w.re 1 with hh | hh
      · exact Or.inl (mem_iUnion.mpr ⟨3, by simp only [side2, mem_ofPred_eq]; exact ⟨h, hr1, hh⟩⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨4, by simp only [side2, mem_ofPred_eq]; exact ⟨h, hh, hr2⟩⟩)

private theorem drawing_eq2 : drawing sq2 pts2 = Rc \ (Oc 0 ∪ Oc 2) := by
  have hU : (⋃ e ∈ sq2.edgeSet, edgeSegment pts2 e) = (⋃ k, side2 k) ∪ mid := by
    ext w
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨e, he, hw⟩
      rcases edge_cases he with ⟨k, rfl⟩ | rfl
      · exact Or.inl ⟨k, by rwa [edgeSegment_cycle] at hw⟩
      · exact Or.inr (by rwa [edgeSegment_mid] at hw)
    · rintro (⟨k, hw⟩ | hw)
      · exact ⟨s(k, k + 1), cycle_edge_mem k, by rwa [edgeSegment_cycle]⟩
      · exact ⟨s(1, 4), mid_edge_mem, by rwa [edgeSegment_mid]⟩
  have hV : range pts2 ⊆ (⋃ k, side2 k) ∪ mid := by
    rintro _ ⟨k, rfl⟩
    exact Or.inl (mem_iUnion.mpr ⟨k, pts2_mem_side k⟩)
  rw [drawing, hU, union_eq_self_of_subset_left hV]
  ext w
  constructor
  · intro hw
    obtain ⟨h1, h2, h3⟩ := drawing_sub w hw
    exact ⟨h1, fun h => h.elim h2 h3⟩
  · rintro ⟨h1, h2⟩
    exact drawing_sup w h1 (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))

private theorem aux_le {u v p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) : |p * u + q * v| ≤ 1 := by
  rw [abs_le] at hu hv ⊢
  constructor <;> nlinarith [mul_nonneg hp (by linarith [hu.1] : 0 ≤ u + 1),
    mul_nonneg hq (by linarith [hv.1] : 0 ≤ v + 1), mul_nonneg hp (by linarith [hu.2] : 0 ≤ 1 - u),
    mul_nonneg hq (by linarith [hv.2] : 0 ≤ 1 - v)]

private theorem aux_lt {u v p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hu : |u| < 1)
    (hv : |v| < 1) : |p * u + q * v| < 1 := by
  rw [abs_lt] at hu hv ⊢
  rcases hp.eq_or_lt with rfl | hp'
  · have : q = 1 := by linarith
    subst this
    constructor <;> linarith [hv.1, hv.2]
  · constructor <;> nlinarith [mul_pos hp' (by linarith [hu.1] : 0 < u + 1),
      mul_nonneg hq (by linarith [hv.1] : 0 ≤ v + 1), mul_pos hp' (by linarith [hu.2] : 0 < 1 - u),
      mul_nonneg hq (by linarith [hv.2] : 0 ≤ 1 - v)]

private theorem convex_Kc (a : ℝ) : Convex ℝ (Kc a) := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  show |(p • x + q • y).re - a| ≤ 1 ∧ |(p • x + q • y).im| ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have e : p * x.re + q * y.re - a = p * (x.re - a) + q * (y.re - a) := by
    linear_combination a * hpq
  rw [e]
  exact ⟨aux_le hp hq hpq hx1 hy1, aux_le hp hq hpq hx2 hy2⟩

private theorem isClosed_Kc (a : ℝ) : IsClosed (Kc a) := by
  have h1 : IsClosed {w : ℂ | |w.re - a| ≤ 1} :=
    isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have h2 : IsClosed {w : ℂ | |w.im| ≤ 1} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter h2

private theorem isOpen_Oc (a : ℝ) : IsOpen (Oc a) := by
  have h1 : IsOpen {w : ℂ | |w.re - a| < 1} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have h2 : IsOpen {w : ℂ | |w.im| < 1} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter h2

private theorem convex_Oc (a : ℝ) : Convex ℝ (Oc a) := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  show |(p • x + q • y).re - a| < 1 ∧ |(p • x + q • y).im| < 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have e : p * x.re + q * y.re - a = p * (x.re - a) + q * (y.re - a) := by
    linear_combination a * hpq
  rw [e]
  exact ⟨aux_lt hp hq hpq hx1 hy1, aux_lt hp hq hpq hx2 hy2⟩

private theorem Oc_subset_Kc (a : ℝ) : Oc a ⊆ Kc a := fun _ hw => ⟨hw.1.le, hw.2.le⟩

private theorem center_mem_Oc (a : ℝ) : (⟨a, 0⟩ : ℂ) ∈ Oc a := by simp [Oc]

private theorem interior_Kc (a : ℝ) : interior (Kc a) = Oc a := by
  have hK : Kc a = (Complex.re ⁻¹' Icc (a - 1) (a + 1)) ∩ (Complex.im ⁻¹' Icc (-1) 1) := by
    ext w
    simp only [Kc, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hK, interior_inter,
    ← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← Complex.isOpenMap_im.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Icc, interior_Icc]
  ext w
  simp only [Oc, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩

private theorem closure_Oc (a : ℝ) : closure (Oc a) = Kc a := by
  have h := (convex_Kc a).closure_interior_eq_closure_of_nonempty_interior
    (by rw [interior_Kc]; exact ⟨_, center_mem_Oc a⟩)
  rwa [interior_Kc, (isClosed_Kc a).closure_eq] at h

private theorem frontier_Oc (a : ℝ) : frontier (Oc a) = Kc a \ Oc a := by
  rw [frontier, closure_Oc, (isOpen_Oc a).interior_eq]

private theorem component_eq {U K D : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) (hK : IsClosed K)
    (hUK : U ⊆ K) (hKD : K \ U ⊆ D) (hUD : ∀ w ∈ U, w ∉ D) {x : ℂ} (hx : x ∈ U) :
    connectedComponentIn Dᶜ x = U := by
  have hUc : U ⊆ Dᶜ := fun w hw => hUD w hw
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := Dᶜ) (x := x)
    refine hC.subset_of_closure_inter_subset hU ⟨x, mem_connectedComponentIn (hUc hx), hx⟩ ?_
    rintro w ⟨hw1, hw2⟩
    have hwK : w ∈ K := closure_minimal hUK hK hw1
    have hwD : w ∈ Dᶜ := connectedComponentIn_subset _ _ hw2
    by_contra hwU
    exact hwD (hKD ⟨hwK, hwU⟩)
  · exact hconv.isPreconnected.subset_connectedComponentIn hx hUc

private theorem not_bounded_component {K D : Set ℂ} (hK : Convex ℝ K) {c : ℂ} (hc : c ∈ K)
    (hKD : Kᶜ ⊆ Dᶜ) {x : ℂ} (hx : x ∉ K) :
    ¬ Bornology.IsBounded (connectedComponentIn Dᶜ x) := by
  have hxc : x ≠ c := fun h => hx (h ▸ hc)
  let ray : Set ℂ := (fun t : ℝ => c + t • (x - c)) '' Ici 1
  have hpc : IsPreconnected ray :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => c + t • (x - c)).continuousOn
  have hrayK : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    apply hx
    have ht1 : 1 ≤ t := ht
    have ht0 : 0 < t := by linarith
    have := hK.add_smul_sub_mem hc hmem
      (t := t⁻¹) ⟨inv_nonneg.mpr ht0.le, inv_le_one_of_one_le₀ ht1⟩
    have e : c + t⁻¹ • (c + t • (x - c) - c) = x := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; abel
    rwa [e] at this
  have hxR : x ∈ ray := ⟨1, mem_Ici.mpr le_rfl, by simp⟩
  have hRsub := hpc.subset_connectedComponentIn hxR (fun p hp => hKD (hrayK hp))
  intro hb
  have hrb : Bornology.IsBounded ray := hb.subset hRsub
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hrb
  have hxn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  set t := max 1 ((C + ‖c‖ + 1) / ‖x - c‖) with ht
  have h1 : 1 ≤ t := le_max_left _ _
  have h2 := hC _ ⟨t, h1, rfl⟩
  have h3 : ‖t • (x - c)‖ ≤ ‖c + t • (x - c)‖ + ‖c‖ := by
    have := norm_sub_le (c + t • (x - c)) c
    simpa using this
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h3
  have h4 : (C + ‖c‖ + 1) / ‖x - c‖ ≤ t := le_max_right _ _
  rw [div_le_iff₀ hxn] at h4
  linarith [norm_nonneg c]

private theorem convex_Rc : Convex ℝ Rc := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  show -1 ≤ (p • x + q • y).re ∧ (p • x + q • y).re ≤ 3 ∧ |(p • x + q • y).im| ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨?_, ?_, aux_le hp hq hpq hx3 hy3⟩
  · nlinarith [mul_nonneg hp (by linarith : 0 ≤ x.re + 1),
      mul_nonneg hq (by linarith : 0 ≤ y.re + 1)]
  · nlinarith [mul_nonneg hp (by linarith : 0 ≤ 3 - x.re),
      mul_nonneg hq (by linarith : 0 ≤ 3 - y.re)]

private theorem bd_sub (a : ℝ) (ha : a = 0 ∨ a = 2) : Kc a \ Oc a ⊆ Rc \ (Oc 0 ∪ Oc 2) := by
  rcases ha with rfl | rfl <;> rintro w ⟨⟨hk1, hk2⟩, hO⟩ <;> rw [abs_le] at hk1 <;>
    refine ⟨⟨by linarith [hk1.1, hk1.2], by linarith [hk1.1, hk1.2], hk2⟩, ?_⟩ <;>
    rintro (h | h)
  · exact hO h
  · obtain ⟨h1, -⟩ := h; rw [abs_lt] at h1; linarith [hk1.2, h1.1]
  · obtain ⟨h1, -⟩ := h; rw [abs_lt] at h1; linarith [hk1.1, h1.2]
  · exact hO h

private theorem Oc_notin_drawing (a : ℝ) (ha : a = 0 ∨ a = 2) :
    ∀ w ∈ Oc a, w ∉ drawing sq2 pts2 := by
  intro w hw hD
  rw [drawing_eq2] at hD
  exact hD.2 (by rcases ha with rfl | rfl; exacts [Or.inl hw, Or.inr hw])

private theorem mem_compl_drawing {w : ℂ} :
    w ∈ (drawing sq2 pts2)ᶜ ↔ w ∈ Oc 0 ∨ w ∈ Oc 2 ∨ w ∉ Rc := by
  rw [mem_compl_iff, drawing_eq2, mem_sdiff]
  by_cases h : w ∈ Rc
  · simp only [h, true_and, not_not, mem_union]
    tauto
  · simp [h]

private theorem component_Oc (a : ℝ) (ha : a = 0 ∨ a = 2) {x : ℂ} (hx : x ∈ Oc a) :
    connectedComponentIn (drawing sq2 pts2)ᶜ x = Oc a :=
  component_eq (isOpen_Oc a) (convex_Oc a) (isClosed_Kc a) (Oc_subset_Kc a)
    (by rw [drawing_eq2]; exact bd_sub a ha) (Oc_notin_drawing a ha) hx

private theorem Oc_mem_faces (a : ℝ) (ha : a = 0 ∨ a = 2) : Oc a ∈ faces sq2 pts2 := by
  refine ⟨⟨a, 0⟩, ?_, (component_Oc a ha (center_mem_Oc a)).symm⟩
  exact fun hD => Oc_notin_drawing a ha _ (center_mem_Oc a) hD

private theorem faces_cases {F : Set ℂ} (hF : F ∈ faces sq2 pts2) :
    F = Oc 0 ∨ F = Oc 2 ∨ ¬ Bornology.IsBounded F := by
  obtain ⟨x, hx, rfl⟩ := hF
  rcases mem_compl_drawing.mp hx with h | h | h
  · exact Or.inl (component_Oc 0 (Or.inl rfl) h)
  · exact Or.inr (Or.inl (component_Oc 2 (Or.inr rfl) h))
  · refine Or.inr (Or.inr (not_bounded_component convex_Rc (c := 1) ?_ ?_ h))
    · refine ⟨by norm_num, by norm_num, by simp⟩
    · intro w hw hD
      rw [drawing_eq2] at hD
      exact hw hD.1

private theorem Oc_bounded (a : ℝ) : Bornology.IsBounded (Oc a) := by
  refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := |a| + 2)).subset ?_
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  rw [mem_ball_zero_iff]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ < |a| + 2 := by linarith [abs_sub_abs_le_abs_sub w.re a]

private theorem dualFaces_sq2 : dualFaces sq2 pts2 = {Oc 0, Oc 2} := by
  ext F
  simp only [dualFaces, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hb | hinf⟩
    · rcases faces_cases hF with h | h | h
      exacts [Or.inl h, Or.inr h, absurd hb h]
    · exact absurd hinf (not_infinite_iff_finite.mpr inferInstance)
  · rintro (rfl | rfl)
    · exact ⟨Oc_mem_faces 0 (Or.inl rfl), Or.inl (Oc_bounded 0)⟩
    · exact ⟨Oc_mem_faces 2 (Or.inr rfl), Or.inl (Oc_bounded 2)⟩

private theorem pts2_injective : Function.Injective pts2 := by
  intro i j h
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp [pts2, Complex.ext_iff] at h; done)
      | (exfalso; simp [pts2, Complex.ext_iff] at h; norm_num at h)

private theorem mem_edge_cases (u : Fin 6) (k : Fin 6) : u ∈ s(k, k + 1) ↔ u = k ∨ u = k + 1 := by
  simp [Sym2.mem_iff]

private theorem isPlaneStraightGraph2 : IsPlaneStraightGraph sq2 pts2 := by
  refine ⟨pts2_injective, ?_, ?_, fun K _ => ⟨Set.toFinite _, Set.toFinite _⟩⟩
  · rintro e he e' he' hne p ⟨hp, hp'⟩
    rcases edge_cases he with ⟨k, rfl⟩ | rfl <;> rcases edge_cases he' with ⟨k', rfl⟩ | rfl
    · rw [edgeSegment_cycle] at hp hp'
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases k' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [side2, mem_ofPred_eq] at hp hp'
      all_goals first
        | exact absurd rfl hne
        | (exfalso; linarith)
        | (refine ⟨0, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨1, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨2, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨3, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨4, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨5, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
    · rw [edgeSegment_cycle] at hp
      rw [edgeSegment_mid] at hp'
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [side2, mid, mem_ofPred_eq] at hp hp'
      all_goals first
        | (exfalso; linarith)
        | (refine ⟨1, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨4, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
    · rw [edgeSegment_mid] at hp
      rw [edgeSegment_cycle] at hp'
      rcases fin6_cases k' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [side2, mid, mem_ofPred_eq] at hp hp'
      all_goals first
        | (exfalso; linarith)
        | (refine ⟨1, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
        | (refine ⟨4, by simp, by simp, Complex.ext ?_ ?_⟩ <;> simp [pts2] <;> linarith)
    · exact absurd rfl hne
  · intro e he w hw hmem
    rcases edge_cases he with ⟨k, rfl⟩ | rfl
    · rw [edgeSegment_cycle] at hmem
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; apply hw; simp; done)
        | (exfalso; simp [pts2, side2] at hmem; done)
        | (exfalso; simp [pts2, side2] at hmem; norm_num at hmem)
    · rw [edgeSegment_mid] at hmem
      rcases fin6_cases w with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; apply hw; simp; done)
        | (exfalso; simp [pts2, mid] at hmem; done)
        | (exfalso; simp [pts2, mid] at hmem; norm_num at hmem)

private def corner (a : ℝ) : Fin 4 → ℂ := ![⟨a + 1, 1⟩, ⟨a - 1, 1⟩, ⟨a - 1, -1⟩, ⟨a + 1, -1⟩]

private theorem corner_mem_Kc (a : ℝ) (j : Fin 4) : corner a j ∈ Kc a := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [corner, Kc]

private theorem corner_notMem_Oc (a : ℝ) (j : Fin 4) : corner a j ∉ Oc a := by
  rintro ⟨-, h⟩
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [corner] at h

private theorem convexHull_corner (a : ℝ) : convexHull ℝ (range (corner a)) = Kc a := by
  apply Subset.antisymm
  · exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact corner_mem_Kc a j) (convex_Kc a)
  · intro w hw
    obtain ⟨h1, h2⟩ := hw
    rw [abs_le] at h1 h2
    have hT : (⟨w.re, 1⟩ : ℂ) ∈ convexHull ℝ (range (corner a)) := by
      have : (⟨w.re, 1⟩ : ℂ) ∈ segment ℝ (corner a 1) (corner a 0) := by
        simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [seg_horiz (by linarith)]
        exact ⟨rfl, by linarith, by linarith⟩
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) this
    have hB : (⟨w.re, -1⟩ : ℂ) ∈ convexHull ℝ (range (corner a)) := by
      have : (⟨w.re, -1⟩ : ℂ) ∈ segment ℝ (corner a 2) (corner a 3) := by
        simp only [corner, Matrix.cons_val]
        rw [seg_horiz (by linarith)]
        exact ⟨rfl, by linarith, by linarith⟩
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) this
    refine (convex_convexHull ℝ _).segment_subset hB hT ?_
    rw [seg_vert (by norm_num)]
    exact ⟨rfl, h2.1, h2.2⟩

private theorem isInscribedAt_Oc (a : ℝ) (hcorn : range (corner a) ⊆ faceCorners pts2 (Oc a))
    (hsph : faceCorners pts2 (Oc a) ⊆ sphere (⟨a, 0⟩ : ℂ) (Real.sqrt 2)) :
    IsInscribedAt pts2 (Real.sqrt 2) ⟨a, 0⟩ (Oc a) := by
  have hKc : faceCorners pts2 (Oc a) ⊆ Kc a := fun p hp => by
    have := hp.2
    rw [frontier_Oc] at this
    exact this.1
  refine ⟨center_mem_Oc a, hsph, ?_⟩
  apply Subset.antisymm
  · intro w hw
    have h1 : w ∈ interior (Kc a) := by rwa [interior_Kc]
    rw [← convexHull_corner a] at h1
    exact interior_mono (convexHull_mono hcorn) h1
  · intro w hw
    have := interior_mono (convexHull_min hKc (convex_Kc a)) hw
    rwa [interior_Kc] at this

private theorem corner_mem_faceCorners (a : ℝ) (j : Fin 4) (k : Fin 6) (hk : pts2 k = corner a j) :
    corner a j ∈ faceCorners pts2 (Oc a) := by
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [frontier_Oc]
  exact ⟨corner_mem_Kc a j, corner_notMem_Oc a j⟩

private theorem range_corner_sub (a : ℝ) (ha : a = 0 ∨ a = 2) :
    range (corner a) ⊆ faceCorners pts2 (Oc a) := by
  rintro _ ⟨j, rfl⟩
  rcases ha with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact corner_mem_faceCorners 0 0 1
      (Complex.ext (by simp [pts2, corner]) (by simp [pts2, corner]))
  · exact corner_mem_faceCorners 0 1 2
      (Complex.ext (by simp [pts2, corner]) (by simp [pts2, corner]))
  · exact corner_mem_faceCorners 0 2 3
      (Complex.ext (by simp [pts2, corner]) (by simp [pts2, corner]))
  · exact corner_mem_faceCorners 0 3 4
      (Complex.ext (by simp [pts2, corner]) (by simp [pts2, corner]))
  · exact corner_mem_faceCorners 2 0 0
      (Complex.ext (by norm_num [pts2, corner]) (by norm_num [pts2, corner]))
  · exact corner_mem_faceCorners 2 1 1
      (Complex.ext (by norm_num [pts2, corner]) (by norm_num [pts2, corner]))
  · exact corner_mem_faceCorners 2 2 4
      (Complex.ext (by norm_num [pts2, corner]) (by norm_num [pts2, corner]))
  · exact corner_mem_faceCorners 2 3 5
      (Complex.ext (by norm_num [pts2, corner]) (by norm_num [pts2, corner]))

private theorem faceCorners_sub_sphere (a : ℝ) (ha : a = 0 ∨ a = 2) :
    faceCorners pts2 (Oc a) ⊆ sphere (⟨a, 0⟩ : ℂ) (Real.sqrt 2) := by
  rintro _ ⟨⟨k, rfl⟩, hfr⟩
  rw [frontier_Oc] at hfr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hfr
  rw [mem_sphere, Complex.dist_eq_re_im]
  rcases ha with rfl | rfl <;> rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; simp [pts2] at h1; done)
    | (exfalso; simp [pts2] at h1; norm_num at h1; done)
    | (simp [pts2]; norm_num)

private theorem isIsoradial_sq2 : IsIsoradial (Real.sqrt 2) sq2 pts2 := by
  refine ⟨by positivity, isPlaneStraightGraph2, ?_⟩
  intro F hF
  rw [dualFaces_sq2, mem_insert_iff, mem_singleton_iff] at hF
  rcases hF with rfl | rfl
  · exact ⟨⟨0, 0⟩, isInscribedAt_Oc 0 (range_corner_sub 0 (Or.inl rfl))
      (faceCorners_sub_sphere 0 (Or.inl rfl))⟩
  · exact ⟨⟨2, 0⟩, isInscribedAt_Oc 2 (range_corner_sub 2 (Or.inr rfl))
      (faceCorners_sub_sphere 2 (Or.inr rfl))⟩

private theorem norm_pair {i j : Fin 6} (h : sq2.Adj i j) : ‖pts2 j - pts2 i‖ = 2 := by
  have h' := sq2_adj.mp h
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert h'; decide)
    | (simp [pts2, Complex.norm_def, Complex.normSq_apply]; norm_num)

private theorem halfAngle_eq_of_norm_two {p q : ℂ} (h : ‖q - p‖ = 2) :
    halfAngle (Real.sqrt 2) p q = Real.pi / 4 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : 2 / (2 * Real.sqrt 2) = Real.sqrt 2 / 2 := by
    field_simp
    linarith
  rw [halfAngle, h, this, ← Real.cos_pi_div_four,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private theorem mid_sub_frontier (a : ℝ) (ha : a = 0 ∨ a = 2) : mid ⊆ frontier (Oc a) := by
  rw [frontier_Oc]
  rintro w ⟨h1, h2, h3⟩
  rcases ha with rfl | rfl
  · refine ⟨⟨by rw [h1]; norm_num, by rw [abs_le]; exact ⟨h2, h3⟩⟩, ?_⟩
    rintro ⟨h4, -⟩
    rw [h1] at h4
    norm_num at h4
  · refine ⟨⟨by rw [h1]; norm_num, by rw [abs_le]; exact ⟨h2, h3⟩⟩, ?_⟩
    rintro ⟨h4, -⟩
    rw [h1] at h4
    norm_num at h4

private theorem Oc0_mem_dualFaces : Oc 0 ∈ dualFaces sq2 pts2 := by
  rw [dualFaces_sq2]; exact mem_insert _ _

private theorem Oc2_mem_dualFaces : Oc 2 ∈ dualFaces sq2 pts2 := by
  rw [dualFaces_sq2]; exact mem_insert_of_mem _ (mem_singleton _)

private theorem Oc0_ne_Oc2 : Oc 0 ≠ Oc 2 := fun h => by
  have := center_mem_Oc 0
  rw [h] at this
  obtain ⟨h1, -⟩ := this
  norm_num at h1

private theorem adj_1_4 : sq2.Adj 1 4 := by
  rw [← SimpleGraph.mem_edgeSet]; exact mid_edge_mem

private theorem segment_1_4 : segment ℝ (pts2 1) (pts2 4) = mid := by
  rw [← edgeSegment_mk, edgeSegment_mid]

private theorem hasRhombus_1_4 : HasRhombus sq2 pts2 1 4 :=
  ⟨Oc 0, Oc0_mem_dualFaces, Oc 2, Oc2_mem_dualFaces, Oc0_ne_Oc2,
    by rw [segment_1_4]; exact mid_sub_frontier 0 (Or.inl rfl),
    by rw [segment_1_4]; exact mid_sub_frontier 2 (Or.inr rfl)⟩

private theorem hasBoundedAngles_sq2 : HasBoundedAngles (Real.sqrt 2) (Real.pi / 4) sq2 pts2 := by
  refine ⟨isIsoradial_sq2, ⟨by positivity, le_rfl⟩, ?_⟩
  rintro a b hab -
  rw [halfAngle_eq_of_norm_two (norm_pair hab)]
  exact ⟨le_rfl, by linarith⟩

private theorem faceCenter_Oc (a : ℝ) (ha : a = 0 ∨ a = 2) :
    faceCenter pts2 (Real.sqrt 2) (Oc a) = ⟨a, 0⟩ :=
  (isInscribedAt_Oc a (range_corner_sub a ha) (faceCorners_sub_sphere a ha)).faceCenter_eq

-- The edge from `1 + i` to `1 - i` has the two squares on its sides: the rhombus of the diamond
-- graph on it has the circumcenters `0` and `2` as one diagonal, of length `2`.
private theorem rhombus_sq2 :
    faceCenter pts2 (Real.sqrt 2) (Oc 0) + faceCenter pts2 (Real.sqrt 2) (Oc 2) =
        pts2 1 + pts2 4 ∧
      ‖faceCenter pts2 (Real.sqrt 2) (Oc 2) - faceCenter pts2 (Real.sqrt 2) (Oc 0)‖ = 2 := by
  have h := isIsoradial_sq2.rhombus adj_1_4 Oc0_mem_dualFaces Oc2_mem_dualFaces Oc0_ne_Oc2
    (by rw [segment_1_4]; exact mid_sub_frontier 0 (Or.inl rfl))
    (by rw [segment_1_4]; exact mid_sub_frontier 2 (Or.inr rfl))
  obtain ⟨h1, -, -, hsin, -⟩ := h
  refine ⟨h1, ?_⟩
  rw [hsin, halfAngle_eq_of_norm_two (norm_pair adj_1_4), Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

-- Both diagonals of that rhombus have length at least `2 √2 sin (π / 4) = 2`.
private theorem diagonals_sq2 :
    2 * Real.sqrt 2 * Real.sin (Real.pi / 4) ≤ ‖pts2 4 - pts2 1‖ ∧
      2 * Real.sqrt 2 * Real.sin (Real.pi / 4) ≤
        ‖faceCenter pts2 (Real.sqrt 2) (Oc 2) - faceCenter pts2 (Real.sqrt 2) (Oc 0)‖ :=
  (hasBoundedAngles_sq2.diagonals_ge adj_1_4 Oc0_mem_dualFaces Oc2_mem_dualFaces Oc0_ne_Oc2
    (by rw [segment_1_4]; exact mid_sub_frontier 0 (Or.inl rfl))
    (by rw [segment_1_4]; exact mid_sub_frontier 2 (Or.inr rfl))).2

end MathlibExtTest.Geometry.IsoradialGraph
