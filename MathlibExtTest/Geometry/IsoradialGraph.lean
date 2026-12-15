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

The hypotheses of `IsIsoradial` are satisfiable and not vacuous: the cycle on the four corners
`±1 ± i` of a square is `√2`-isoradial. Its only bounded face is the open square, which is inscribed
in the circle of radius `√2` about `0` (`isIsoradial_sq`), and it is not `1`-isoradial
(`not_isIsoradial_one`). The half-angle of each edge is `π / 4`, the value for the square grid.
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
  refine ⟨pts_injective, ?_, ?_⟩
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

end MathlibExtTest.Geometry.IsoradialGraph
