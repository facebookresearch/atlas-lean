/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Real

/-!
# Anchored rectangle packing in the unit square

Every finite family of anchors in the closed unit square containing the origin admits
rectangles in that square, each with its corresponding anchor as its lower-left corner.
The open interiors are pairwise disjoint and contain no anchors. The union of the closed
rectangles has Lebesgue area at least `0.09121`.

Promoted from this repository's FormalizedPapers formalization of Dumitrescu and Tóth,
*Packing anchored rectangles*, arXiv:1107.5102v1, Theorem 8. The proof reuses the formalization's
private area-maximization argument over coordinate-admissible upper-right corners after sorting
the anchors by descending coordinate sum.
-/

namespace AnchoredRectanglePacking

open MeasureTheory Set
open scoped BigOperators

private abbrev PackingPoint := ℝ × ℝ

/-- The interior of the closed axis-parallel rectangle with corners `p` and `q`. -/
private def PackingRectangle (p q : PackingPoint) : Set PackingPoint :=
  Ioo p.1 q.1 ×ˢ Ioo p.2 q.2

/-- Rectangle area, used with nonnegative side lengths in packing statements. -/
private def PackingArea (p q : PackingPoint) : ℝ :=
  (q.1 - p.1) * (q.2 - p.2)

/-- An upper-right corner for anchor `p`, within the unit square when `p ∈ [0,1]²`. -/
private def PackingCorner (p q : PackingPoint) : Prop :=
  p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ p.2 ≤ q.2 ∧ q.2 ≤ 1
private def NumericalAdmissible {n : ℕ} (s : Fin n → PackingPoint) (i : Fin n)
    (q : PackingPoint) : Prop :=
  PackingCorner (s i) q ∧ ∀ j, j < i → q.1 ≤ (s j).1 ∨ q.2 ≤ (s j).2

private def NumericalPacking {n : ℕ} (s t : Fin n → PackingPoint) : Prop :=
  ∀ i, NumericalAdmissible s i (t i) ∧
    ∀ q, NumericalAdmissible s i q → PackingArea (s i) q ≤ PackingArea (s i) (t i)

private noncomputable def planeMeasure : Measure PackingPoint :=
  (volume.restrict (Icc (-1 : ℝ) 2)).prod (volume.restrict (Icc (-1 : ℝ) 2))

private instance : IsFiniteMeasure planeMeasure := by
  unfold planeMeasure
  infer_instance

private noncomputable def area (E : Set PackingPoint) : ℝ := planeMeasure.real E

private def square : Set PackingPoint := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private lemma area_mono {E F : Set PackingPoint} (h : E ⊆ F) : area E ≤ area F :=
  measureReal_mono h

private lemma area_union_le (E F : Set PackingPoint) :
    area (E ∪ F) ≤ area E + area F := measureReal_union_le E F

private lemma planeMeasure_eq :
    planeMeasure = volume.restrict (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) := by
  rw [planeMeasure, Measure.prod_restrict, Measure.volume_eq_prod]

private lemma area_eq {E : Set PackingPoint}
    (h : E ⊆ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) : area E = volume.real E := by
  rw [area, planeMeasure_eq, measureReal_restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
    inter_eq_self_of_subset_left h]

private lemma area_box_le (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    area (Ioc a b ×ˢ Ioc c d) ≤ (b - a) * (d - c) := by
  have hf : volume (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Ioc]
    finiteness
  calc
    area (Ioc a b ×ˢ Ioc c d) ≤ volume.real (Ioc a b ×ˢ Ioc c d) := by
      apply ENNReal.toReal_mono hf
      rw [planeMeasure_eq]
      exact Measure.restrict_le_self _
    _ = (b - a) * (d - c) := by
      rw [Measure.volume_eq_prod, measureReal_prod_prod]
      simp [hab, hcd]

private lemma area_open_box (a b c d : ℝ)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hc : -1 ≤ c) (hcd : c ≤ d) (hd : d ≤ 2) :
    area (Ioo a b ×ˢ Ioo c d) = (b - a) * (d - c) := by
  rw [area_eq (by
    intro p hp
    exact ⟨⟨ha.trans hp.1.1.le, hp.1.2.le.trans hb⟩,
      ⟨hc.trans hp.2.1.le, hp.2.2.le.trans hd⟩⟩)]
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioo_of_le hab, Real.volume_real_Ioo_of_le hcd]

private lemma area_square : area square = 1 := by
  rw [square, area_open_box] <;> norm_num

private def tile {n : ℕ} (s : Fin n → PackingPoint) (i : Fin n) : Set PackingPoint :=
  {p | (s i).1 < p.1 ∧ p.1 < 1 ∧ (s i).2 < p.2 ∧ p.2 < 1 ∧
    ∀ j, j < i → p.1 ≤ (s j).1 ∨ p.2 ≤ (s j).2}

private lemma tile_measurable {n : ℕ} (s : Fin n → PackingPoint) (i : Fin n) :
    MeasurableSet (tile s i) := by
  unfold tile
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_fst
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_fst measurable_const
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_snd
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_snd measurable_const
  change MeasurableSet {p : PackingPoint | ∀ j, j < i → p.1 ≤ (s j).1 ∨ p.2 ≤ (s j).2}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun (_ : j < i) =>
    (measurableSet_le (show Measurable (Prod.fst : PackingPoint → ℝ) from measurable_fst)
      (measurable_const (a := (s j).1))).union
      (measurableSet_le measurable_snd (measurable_const (a := (s j).2))))

private lemma tile_subset {n : ℕ} (s : Fin n → PackingPoint)
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (i : Fin n) : tile s i ⊆ square := by
  intro p hp
  exact ⟨⟨lt_of_le_of_lt (hs i).1.1 hp.1, hp.2.1⟩,
    ⟨lt_of_le_of_lt (hs i).2.1 hp.2.2.1, hp.2.2.2.1⟩⟩

private lemma coordinate_admissible {n : ℕ} {s : Fin n → PackingPoint}
    {i : Fin n} {q : PackingPoint} (hc : PackingCorner (s i) q)
    (he : ∀ j, j < i → q.1 ≤ (s j).1 ∨ q.2 ≤ (s j).2) :
    NumericalAdmissible s i q := by
  exact ⟨hc, he⟩

private lemma tile_disjoint_quadrant {n : ℕ} {s : Fin n → PackingPoint}
    {i : Fin n} {q : PackingPoint} (ht : NumericalAdmissible s i q) {j : Fin n} (hj : j < i) :
    Disjoint (PackingRectangle (s i) q) (Ioi (s j).1 ×ˢ Ioi (s j).2) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases ht.2 j hj with hx | hy
  · exact (not_lt_of_ge (hp.1.2.le.trans hx)) hq.1
  · exact (not_lt_of_ge (hp.2.2.le.trans hy)) hq.2

private lemma tile_point_bound {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) {i : Fin n} {p : PackingPoint} (hp : p ∈ tile s i) :
    (p.1 - (s i).1) * (p.2 - (s i).2) ≤ PackingArea (s i) (t i) := by
  exact (ht i).2 p (coordinate_admissible
    ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le⟩ hp.2.2.2.2)

private lemma rectangle_area_nonneg {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) (i : Fin n) : 0 ≤ PackingArea (s i) (t i) :=
  mul_nonneg (sub_nonneg.mpr (ht i).1.1.1) (sub_nonneg.mpr (ht i).1.1.2.2.1)

private lemma area_closed_box_le (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    area (Icc a b ×ˢ Icc c d) ≤ (b - a) * (d - c) := by
  have hf : volume (Icc a b ×ˢ Icc c d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    finiteness
  calc
    area (Icc a b ×ˢ Icc c d) ≤ volume.real (Icc a b ×ˢ Icc c d) := by
      apply ENNReal.toReal_mono hf
      rw [planeMeasure_eq]
      exact Measure.restrict_le_self _
    _ = (b - a) * (d - c) := by
      rw [Measure.volume_eq_prod, measureReal_prod_prod]
      simp [hab, hcd]

private lemma area_union_bound {E F G : Set PackingPoint} (h : E ⊆ F ∪ G) :
    area E ≤ area F + area G := (area_mono h).trans (area_union_le F G)

private lemma area_geometric_bound (E : Set PackingPoint) (x y w h a r : ℝ)
    (hw : 0 < w) (hh : 0 ≤ h) (ha : 0 ≤ a) (hr : 1 < r)
    (hE : ∀ p ∈ E, x < p.1 ∧ p.1 ≤ x + w ∧ y < p.2 ∧ p.2 ≤ y + h)
    (hA : ∀ p ∈ E, (p.1 - x) * (p.2 - y) ≤ a) (N : ℕ) :
    area E ≤ (N : ℝ) * (r - 1) * a + w * h / r ^ N := by
  induction N generalizing E w with
  | zero =>
    simpa using (area_mono (show E ⊆ Icc x (x + w) ×ˢ Icc y (y + h) from by
      intro p hp
      rcases hE p hp with ⟨hx, hx', hy, hy'⟩
      exact ⟨⟨hx.le, hx'⟩, ⟨hy.le, hy'⟩⟩)).trans
      (area_closed_box_le x (x + w) y (y + h) (by linarith) (by linarith))
  | succ N ih =>
    have hr0 : 0 < r := by linarith
    have hw' : 0 < w / r := div_pos hw hr0
    have hwle : w / r ≤ w := (div_le_self hw.le hr.le)
    let F := E ∩ {p | p.1 ≤ x + w / r}
    have hF := ih F (w / r) hw' (by
      intro p hp
      exact ⟨(hE p hp.1).1, hp.2, (hE p hp.1).2.2⟩)
      (fun p hp => hA p hp.1)
    have hcover : E ⊆ F ∪ (Icc (x + w / r) (x + w) ×ˢ Icc y (y + a / (w / r))) := by
      intro p hp
      by_cases hc : p.1 ≤ x + w / r
      · exact Or.inl ⟨hp, hc⟩
      · right
        rcases hE p hp with ⟨hx, hx', hy, hy'⟩
        have hb : (w / r) * (p.2 - y) ≤ a :=
          (mul_le_mul_of_nonneg_right (by linarith : w / r ≤ p.1 - x)
            (by linarith)).trans (hA p hp)
        have hb' : p.2 - y ≤ a / (w / r) := (le_div_iff₀ hw').mpr (by nlinarith [hb])
        exact ⟨⟨(not_le.mp hc).le, hx'⟩, ⟨hy.le, by linarith⟩⟩
    have hb := area_closed_box_le (x + w / r) (x + w) y (y + a / (w / r))
      (by linarith) (by have := div_nonneg ha hw'.le; linarith)
    have hid : (x + w - (x + w / r)) * (y + a / (w / r) - y) = (r - 1) * a := by
      field_simp
      ring
    rw [hid] at hb
    have hid' : (N : ℝ) * (r - 1) * a + (w / r) * h / r ^ N + (r - 1) * a =
        (↑(N + 1) : ℝ) * (r - 1) * a + w * h / r ^ (N + 1) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring
    rw [← hid']
    exact (area_union_bound hcover).trans (add_le_add hF hb)

private def rightPart (E : Set PackingPoint) (u : ℝ) : Set PackingPoint :=
  E ∩ {p | u < p.1}

private lemma rightPart_lipschitz {E : Set PackingPoint} (_hE : MeasurableSet E)
    (hb : E ⊆ square) : LipschitzWith 1 (fun u => area (rightPart E u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog huv : u ≤ v generalizing u v
  · simpa only [abs_sub_comm] using this v u (le_of_not_ge huv)
  have hsub : rightPart E v ⊆ rightPart E u := by
    intro p hp
    exact ⟨hp.1, lt_of_le_of_lt huv hp.2⟩
  have hmono := area_mono hsub
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonpos (sub_nonpos.mpr huv)]
  have hcover : rightPart E u ⊆ rightPart E v ∪ (Ioc u v ×ˢ Ioc (0 : ℝ) 1) := by
    intro p hp
    by_cases hv : v < p.1
    · exact Or.inl ⟨hp.1, hv⟩
    · exact Or.inr ⟨⟨hp.2, le_of_not_gt hv⟩, ⟨(hb hp.1).2.1, (hb hp.1).2.2.le⟩⟩
  have h := (area_union_bound hcover).trans
    (add_le_add_right (area_box_le u v 0 1 huv (by norm_num)) _)
  linarith

private lemma rightPart_cut {E : Set PackingPoint} (hE : MeasurableSet E)
    (hb : E ⊆ square) {x a : ℝ} (hx : x ≤ 1)
    (hleft : ∀ p ∈ E, x < p.1) (ha : 0 < a) (harea : a < area E) :
    ∃ u ∈ Ioo x 1, area (rightPart E u) = a := by
  have h0 : rightPart E x = E := by
    ext p
    exact ⟨fun hp => hp.1, fun hp => ⟨hp, hleft p hp⟩⟩
  have h1 : rightPart E 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_lt_of_ge (hb hp.1).1.2.le) hp.2
  have hc : ContinuousOn (fun u => area (rightPart E u)) (Icc x 1) :=
    (rightPart_lipschitz hE hb).continuous.continuousOn
  have ht : a ∈ Icc (area (rightPart E 1)) (area (rightPart E x)) := by
    rw [h0, h1]
    exact ⟨by simpa [area] using ha.le, harea.le⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hx hc ht
  change area (rightPart E u) = a at he
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, he⟩
  · intro heq
    subst u
    rw [h0] at he
    exact harea.ne he.symm
  · intro heq
    subst u
    rw [h1] at he
    exact ha.ne' (by simpa [area] using he.symm)

private lemma rightPart_subset {E : Set PackingPoint} {u v : ℝ} (h : u ≤ v) :
    rightPart E v ⊆ rightPart E u := fun _ hp => ⟨hp.1, lt_of_le_of_lt h hp.2⟩

private lemma rightPart_bound {E : Set PackingPoint} {x y u v H a : ℝ}
    (_hu : x ≤ u) (hv : x ≤ v) (hvu : v ≤ u) (hH : y ≤ H)
    (hb : ∀ p ∈ rightPart E v, y ≤ p.2 ∧ p.2 ≤ H)
    (he : area (rightPart E u) = a) (hr : (u - x) * (H - y) ≤ a) :
    a ≤ area (rightPart E v) ∧ area (rightPart E v) ≤ 2 * a := by
  refine ⟨he ▸ area_mono (rightPart_subset hvu), ?_⟩
  have hcover : rightPart E v ⊆ rightPart E u ∪ (Icc v u ×ˢ Icc y H) := by
    intro p hp
    by_cases hu' : u < p.1
    · exact Or.inl ⟨hp.1, hu'⟩
    · exact Or.inr ⟨⟨hp.2.le, le_of_not_gt hu'⟩, hb p hp⟩
  have h := area_union_bound hcover
  rw [he] at h
  have hc := area_closed_box_le v u y H hvu hH
  have hm := mul_le_mul_of_nonneg_right (by linarith : u - v ≤ u - x) (sub_nonneg.mpr hH)
  linarith

private lemma cut_width_bound {E : Set PackingPoint} {x y v H a B : ℝ}
    (_hv : x ≤ v) (hH : y < H) (ha : 0 < a)
    (he : a ≤ area (rightPart E v)) (hr : (v - x) * (H - y) ≤ a)
    (hb : ∀ p ∈ rightPart E v, p.1 ≤ B ∧ y ≤ p.2 ∧ p.2 ≤ H) :
    x + 2 * (v - x) ≤ B := by
  have hpos : 0 < area (rightPart E v) := ha.trans_le he
  obtain ⟨p, hp⟩ := nonempty_of_measureReal_ne_zero (μ := planeMeasure) hpos.ne'
  have hvB : v ≤ B := hp.2.le.trans (hb p hp).1
  have hs : rightPart E v ⊆ Icc v B ×ˢ Icc y H := by
    intro p hp
    exact ⟨⟨hp.2.le, (hb p hp).1⟩, (hb p hp).2⟩
  have hc := (area_mono hs).trans (area_closed_box_le v B y H hvB hH.le)
  have hm : (v - x) * (H - y) ≤ (B - v) * (H - y) := hr.trans (he.trans hc)
  have := (mul_le_mul_iff_left₀ (sub_pos.mpr hH)).mp hm
  linarith

private lemma positive_rectangle {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) (i : Fin n) (h : 0 < area (tile s i)) :
    0 < PackingArea (s i) (t i) := by
  obtain ⟨p, hp⟩ := nonempty_of_measureReal_ne_zero (μ := planeMeasure) h.ne'
  exact (mul_pos (sub_pos.mpr hp.1) (sub_pos.mpr hp.2.2.1)).trans_le
    (tile_point_bound ht hp)

private lemma horizontal_cut {n : ℕ} (s t : Fin n → PackingPoint)
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (ht : NumericalPacking s t) (i : Fin n)
    (hbad : 5 * PackingArea (s i) (t i) < area (tile s i)) :
    ∃ k : Fin n, k < i ∧ (s i).1 < (s k).1 ∧ (s i).2 < (s k).2 ∧
      (∀ j, j < i → (s j).1 ≤ (s k).1 → (s k).2 ≤ (s j).2) ∧
      area (rightPart (tile s i) (s k).1) ≤ 2 * PackingArea (s i) (t i) ∧
      (s i).1 + 2 * ((s k).1 - (s i).1) ≤ 1 ∧
      (∀ j, j < i → (s j).2 ≤ (s i).2 →
        (s i).1 + 2 * ((s k).1 - (s i).1) ≤ (s j).1) := by
  classical
  let E := tile s i
  let a := PackingArea (s i) (t i)
  have ha0 : 0 ≤ a := rectangle_area_nonneg ht i
  have hA : 0 < area E := by dsimp [E]; linarith
  have ha : 0 < a := positive_rectangle ht i hA
  obtain ⟨u, hu, heu⟩ := rightPart_cut (tile_measurable s i) (tile_subset s hs i)
    (hs i).1.2 (fun p hp => hp.1) ha (by dsimp [E, a] at *; linarith)
  let J : Finset (Fin n) := Finset.univ.filter fun j => j < i ∧ (s j).1 ≤ u
  let Y : Finset ℝ := insert 1 (J.image fun j => (s j).2)
  obtain ⟨H, hHY, hmin⟩ := Y.exists_min_image id ⟨1, Finset.mem_insert_self _ _⟩
  have hH1 : H ≤ 1 := hmin 1 (Finset.mem_insert_self _ _)
  have hHj : ∀ j, j < i → (s j).1 ≤ u → H ≤ (s j).2 := by
    intro j hj hx
    exact hmin _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hx⟩, rfl⟩))
  have hrightpos : 0 < area (rightPart E u) := by simpa [E, heu] using ha
  obtain ⟨p, hp⟩ := nonempty_of_measureReal_ne_zero (μ := planeMeasure) hrightpos.ne'
  have hHp : p.2 ≤ H := by
    rcases Finset.mem_insert.mp hHY with hH | hH
    · rw [hH]
      exact hp.1.2.2.2.1.le
    · obtain ⟨j, hj, hjH⟩ := Finset.mem_image.mp hH
      obtain ⟨_, hji, hjx⟩ := Finset.mem_filter.mp hj
      rcases hp.1.2.2.2.2 j hji with hx | hy
      · exact False.elim ((not_le_of_gt hp.2) (hx.trans hjx))
      · simpa [hjH] using hy
  have hH : (s i).2 < H := hp.1.2.2.1.trans_le hHp
  have hr : (u - (s i).1) * (H - (s i).2) ≤ a := by
    exact (ht i).2 (u, H) (coordinate_admissible
      ⟨hu.1.le, hu.2.le, hH.le, hH1⟩ (by
        intro j hj
        by_cases hx : u ≤ (s j).1
        · exact Or.inl hx
        · exact Or.inr (hHj j hj (le_of_not_ge hx))))
  have hnot : H ≠ 1 := by
    intro hHone
    have he : rightPart E (s i).1 = E := by
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, hp.1⟩⟩
    have hb := rightPart_bound hu.1.le (le_refl (s i).1) hu.1.le hH.le
      (E := E) (by
        intro p hp
        exact ⟨hp.1.2.2.1.le, hHone ▸ hp.1.2.2.2.1.le⟩) heu hr
    rw [he] at hb
    dsimp [E, a] at hb
    linarith [hb.2]
  obtain ⟨k, hk, hkH⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hHY).resolve_left hnot)
  obtain ⟨_, hki, hku⟩ := Finset.mem_filter.mp hk
  have hlow : ∀ p ∈ rightPart E (max (s i).1 (s k).1),
      (s i).2 ≤ p.2 ∧ p.2 ≤ H := by
    intro p hp
    refine ⟨hp.1.2.2.1.le, ?_⟩
    rcases hp.1.2.2.2.2 k hki with hx | hy
    · exact False.elim ((not_le_of_gt hp.2) (hx.trans (le_max_right _ _)))
    · simpa [hkH] using hy
  have hb := rightPart_bound hu.1.le (le_max_left _ _) (max_le hu.1.le hku) hH.le
    hlow heu hr
  have hkx : (s i).1 < (s k).1 := by
    by_contra h
    have he : rightPart E (max (s i).1 (s k).1) = E := by
      rw [max_eq_left (le_of_not_gt h)]
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, hp.1⟩⟩
    rw [he] at hb
    dsimp [E, a] at hb
    linarith [hb.2]
  rw [max_eq_right hkx.le] at hb hlow
  have hrk : ((s k).1 - (s i).1) * (H - (s i).2) ≤ a :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hku _) (sub_nonneg.mpr hH.le)).trans hr
  refine ⟨k, hki, hkx, hkH ▸ hH, fun j hj hx => ?_, hb.2, ?_, ?_⟩
  · simpa [hkH] using hHj j hj (hx.trans hku)
  · exact cut_width_bound hkx.le hH ha hb.1 hrk (by
      intro p hp
      exact ⟨hp.1.2.1.le, hlow p hp⟩)
  · intro j hj hjy
    apply cut_width_bound hkx.le hH ha hb.1 hrk
    intro p hp
    refine ⟨?_, hlow p hp⟩
    rcases hp.1.2.2.2.2 j hj with hx | hy
    · exact hx
    · exact False.elim ((not_le_of_gt hp.1.2.2.1) (hy.trans hjy))

private lemma area_swap (E : Set PackingPoint) : area (Prod.swap ⁻¹' E) = area E := by
  have hm : Measure.map Prod.swap planeMeasure = planeMeasure := by
    exact Measure.prod_swap
  let he : PackingPoint ≃ᵐ PackingPoint := MeasurableEquiv.prodComm
  have hp : MeasurePreserving he planeMeasure planeMeasure := ⟨measurable_swap, hm⟩
  exact congrArg ENNReal.toReal (hp.measure_preimage_equiv E)

private lemma tile_swap {n : ℕ} (s : Fin n → PackingPoint) (i : Fin n) :
    tile (fun j => (s j).swap) i = Prod.swap ⁻¹' tile s i := by
  ext p
  simp only [tile, mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨hy, hy', hx, hx', h⟩
    exact ⟨hx, hx', hy, hy', fun j hj => (h j hj).symm⟩
  · rintro ⟨hx, hx', hy, hy', h⟩
    exact ⟨hy, hy', hx, hx', fun j hj => (h j hj).symm⟩

private lemma admissible_swap {n : ℕ} (s : Fin n → PackingPoint) (i : Fin n)
    (q : PackingPoint) : NumericalAdmissible (fun j => (s j).swap) i q ↔
      NumericalAdmissible s i q.swap := by
  constructor <;> rintro ⟨hc, he⟩
  · exact ⟨⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩, fun j hj => (he j hj).symm⟩
  · exact ⟨⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩, fun j hj => (he j hj).symm⟩

private lemma packing_swap {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) : NumericalPacking (fun j => (s j).swap) (fun j => (t j).swap) := by
  intro i
  refine ⟨(admissible_swap s i (t i).swap).mpr (ht i).1, fun q hq => ?_⟩
  have h := (ht i).2 q.swap ((admissible_swap s i q).mp hq)
  simpa [PackingArea, mul_comm] using h

private def witness (p : PackingPoint) (w : ℝ) : Set PackingPoint :=
  {q | p.2 - w / 2 < q.2 ∧ q.2 < p.2 ∧ p.1 + p.2 < q.1 + q.2 ∧ q.1 < p.1 + w}

private lemma witness_x {p q : PackingPoint} {w : ℝ} (h : q ∈ witness p w) :
    p.1 < q.1 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  linarith

private lemma witness_overlap_iff (p q : PackingPoint) (w v : ℝ) :
    (witness p w ∩ witness q v).Nonempty ↔
      max (p.2 - w / 2) (q.2 - v / 2) < min p.2 q.2 ∧
      max (p.1 + p.2) (q.1 + q.2) < min (p.1 + w) (q.1 + v) + min p.2 q.2 := by
  constructor
  · rintro ⟨r, hr, hs⟩
    refine ⟨lt_of_lt_of_le ?_ (le_min hr.2.1.le hs.2.1.le), ?_⟩
    · exact max_lt hr.1 hs.1
    · exact (max_lt hr.2.2.1 hs.2.2.1).trans
        (add_lt_add (lt_min hr.2.2.2 hs.2.2.2) (lt_min hr.2.1 hs.2.1))
  · rintro ⟨h1, h2⟩
    let Y := max (max (p.2 - w / 2) (q.2 - v / 2))
      (max (p.1 + p.2) (q.1 + q.2) - min (p.1 + w) (q.1 + v))
    have hY : Y < min p.2 q.2 := max_lt h1 (by linarith)
    let y := (Y + min p.2 q.2) / 2
    have hy1 : Y < y := by dsimp [y]; linarith
    have hy2 : y < min p.2 q.2 := by dsimp [y]; linarith
    have hx0 : max (p.1 + p.2) (q.1 + q.2) - y < min (p.1 + w) (q.1 + v) := by
      have h := le_max_right (max (p.2 - w / 2) (q.2 - v / 2))
        (max (p.1 + p.2) (q.1 + q.2) - min (p.1 + w) (q.1 + v))
      change _ ≤ Y at h
      linarith
    let x := (max (p.1 + p.2) (q.1 + q.2) - y + min (p.1 + w) (q.1 + v)) / 2
    have hx1 : max (p.1 + p.2) (q.1 + q.2) < x + y := by dsimp [x]; linarith
    have hx2 : x < min (p.1 + w) (q.1 + v) := by dsimp [x]; linarith
    have hy0 : max (p.2 - w / 2) (q.2 - v / 2) < y :=
      (le_max_left _ _).trans_lt hy1
    exact ⟨(x, y),
      ⟨(le_max_left _ _).trans_lt hy0, hy2.trans_le (min_le_left _ _),
        (le_max_left _ _).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt hy0, hy2.trans_le (min_le_right _ _),
        (le_max_right _ _).trans_lt hx1, hx2.trans_le (min_le_right _ _)⟩⟩

private lemma index_of_sum_lt {n : ℕ} {s : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    {i j : Fin n} (h : (s i).1 + (s i).2 < (s j).1 + (s j).2) : j < i := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((not_lt_of_ge (ho i j hij)) h)
  · subst j
    exact False.elim (lt_irrefl _ h)
  · exact hij

private lemma overlap_geometry {n : ℕ} {s : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    (V : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i ∈ V, 0 < w i)
    (hb : ∀ i ∈ V, ∀ j, j < i → (s j).2 ≤ (s i).2 →
      (s i).1 + 2 * w i ≤ (s j).1)
    (hc : ∀ i ∈ V, ∃ k, k < i ∧ (s k).1 = (s i).1 + w i ∧ (s i).2 < (s k).2 ∧
      ∀ j, j < i → (s j).1 ≤ (s k).1 → (s k).2 ≤ (s j).2)
    {i j : Fin n} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j)
    (hy : (s j).2 ≤ (s i).2)
    (hh : (witness (s i) (w i) ∩ witness (s j) (w j)).Nonempty) :
    i < j ∧ (s j).2 < (s i).2 ∧
      (s i).2 - (s j).2 < w i / 2 ∧
      (s j).1 + (s j).2 ≤ (s i).1 + (s i).2 ∧
      (s i).1 + 2 * w i ≤ (s j).1 + w j ∧ 3 * w i ≤ 2 * w j := by
  obtain ⟨p, hpi, hpj⟩ := hh
  have hxj := witness_x hpj
  have hji : ¬ j < i := by
    intro h
    have hb' := hb i hi j h hy
    linarith [hpi.2.2.2, hw i hi]
  have hij' : i < j := lt_of_le_of_ne (le_of_not_gt hji) hij
  have hdi := ho i j hij'
  have hdiff : (s i).2 - (s j).2 < w i / 2 := by
    linarith [hpi.1, hpj.2.1]
  obtain ⟨k, hk, hkx, hky, hmin⟩ := hc j hj
  have hxik : (s i).1 < (s k).1 := by
    linarith [hpi.2.2.1, hpj.2.1, hpj.2.2.2]
  have hkyi := hmin i hij' hxik.le
  have hdk : (s i).1 + (s i).2 < (s k).1 + (s k).2 := by
    linarith [hpi.2.2.1, hpj.2.1, hpj.2.2.2]
  have hki := index_of_sum_lt ho hdk
  have hb' := hb i hi k hki hkyi
  have hys : (s j).2 < (s i).2 := hky.trans_le hkyi
  refine ⟨hij', hys, hdiff, hdi, ?_, ?_⟩
  · simpa [hkx] using hb'
  · linarith

private lemma strips_disjoint {n : ℕ} {s : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    {i j : Fin n} {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hb : ∀ k, k < i → (s k).2 ≤ (s i).2 → (s i).1 + 2 * w ≤ (s k).1)
    (hy : (s j).2 ≤ (s i).2) (hd : (s i).2 - (s j).2 < w / 2)
    (hh : Disjoint (witness (s i) w) (witness (s j) v)) :
    Disjoint (Ioo ((s i).1 + (s i).2) ((s i).1 + (s i).2 + w))
      (Ioo ((s j).1 + (s j).2) ((s j).1 + (s j).2 + v)) := by
  apply Set.disjoint_left.mpr
  intro u hui huj
  have hdx : (s j).1 + (s j).2 ≤ (s i).1 + (s i).2 := by
    by_contra h
    have hj := index_of_sum_lt ho (lt_of_not_ge h)
    have hb' := hb j hj hy
    linarith [huj.1, hui.2]
  have hov : (witness (s i) w ∩ witness (s j) v).Nonempty := by
    apply (witness_overlap_iff _ _ _ _).mpr
    rw [min_eq_right hy, max_eq_left hdx]
    refine ⟨max_lt (by linarith) (by linarith), ?_⟩
    rw [← min_add_add_right, lt_min_iff]
    constructor
    · linarith
    · linarith [hui.1, huj.2]
  obtain ⟨p, hpi, hpj⟩ := hov
  exact Set.disjoint_left.mp hh hpi hpj

private lemma interval_square_sum {ι : Type*} (V : Finset ι)
    (d w : ι → ℝ) (L H : ℝ) (hLH : L ≤ H)
    (hw : ∀ i ∈ V, 0 < w i)
    (hd : ∀ i ∈ V, L ≤ d i ∧ d i + 3 * w i / 2 ≤ H)
    (hh : (↑V : Set ι).Pairwise fun i j =>
      Disjoint (Ioo (d i) (d i + w i)) (Ioo (d j) (d j + w j))) :
    ∑ i ∈ V, (w i) ^ 2 ≤ (H - L) ^ 2 / 2 := by
  classical
  induction V using Finset.strongInductionOn generalizing L with
  | _ V ih =>
    by_cases hV : V.Nonempty
    · obtain ⟨i, hi, hmin⟩ := V.exists_min_image d hV
      let W := V.erase i
      have hW : W ⊂ V := Finset.erase_ssubset hi
      have hwW : ∀ k ∈ W, 0 < w k := fun k hk => hw k (Finset.mem_of_mem_erase hk)
      have hbefore : ∀ k ∈ W, d i + w i ≤ d k := by
        intro k hk
        have hkV := Finset.mem_of_mem_erase hk
        have hki := (Finset.mem_erase.mp hk).1
        have hdis := hh hi hkV hki.symm
        have hdi := hmin k hkV
        by_contra h
        have hx : d k < min (d i + w i) (d k + w k) :=
          lt_min (lt_of_not_ge h) (by linarith [hw k hkV])
        let x := (d k + min (d i + w i) (d k + w k)) / 2
        have hx1 : d k < x := by dsimp [x]; linarith
        have hx2 : x < min (d i + w i) (d k + w k) := by dsimp [x]; linarith
        exact Set.disjoint_left.mp hdis
          ⟨hdi.trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩
          ⟨hx1, hx2.trans_le (min_le_right _ _)⟩
      have hdW : ∀ k ∈ W, d i + w i ≤ d k ∧ d k + 3 * w k / 2 ≤ H :=
        fun k hk => ⟨hbefore k hk, (hd k (Finset.mem_of_mem_erase hk)).2⟩
      have hWsum := ih W hW (d i + w i) (by linarith [(hd i hi).2, hw i hi]) hwW hdW
        (hh.mono (Finset.erase_subset i V))
      have hsum : ∑ k ∈ V, (w k) ^ 2 = (w i) ^ 2 + ∑ k ∈ W, (w k) ^ 2 := by
        exact (Finset.add_sum_erase V (fun k => (w k) ^ 2) hi).symm
      rw [hsum]
      have hdi := (hd i hi).1
      have hdiH : d i ≤ H := by linarith [(hd i hi).2, hw i hi]
      have hsq : (H - d i) ^ 2 ≤ (H - L) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hdi) (sub_nonneg.mpr hdiH)]
      have hprod := mul_nonneg (hw i hi).le (show 0 ≤ H - d i - 3 * w i / 2 by
        linarith [(hd i hi).2])
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV]
      simp only [Finset.sum_empty]
      positivity

private lemma witness_forest {n : ℕ} {s : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    (V : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i ∈ V, 0 < w i)
    (hb : ∀ i ∈ V, ∀ j, j < i → (s j).2 ≤ (s i).2 → (s i).1 + 2 * w i ≤ (s j).1)
    (hc : ∀ i ∈ V, ∃ k, k < i ∧ (s k).1 = (s i).1 + w i ∧ (s i).2 < (s k).2 ∧
      ∀ j, j < i → (s j).1 ≤ (s k).1 → (s k).2 ≤ (s j).2) :
    ∃ R ⊆ V, (↑R : Set (Fin n)).Pairwise (fun i j =>
      Disjoint (witness (s i) (w i)) (witness (s j) (w j))) ∧
      (∑ i ∈ V, (w i) ^ 2) ≤ 2 * ∑ i ∈ R, (w i) ^ 2 := by
  classical
  let B := fun i => V.filter fun j => (s j).2 < (s i).2 ∧
    (witness (s i) (w i) ∩ witness (s j) (w j)).Nonempty
  have hP : ∀ i, ∃ p : Fin n, (B i = ∅ ∧ p = i) ∨
      (p ∈ B i ∧ ∀ j ∈ B i, (s j).2 ≤ (s p).2) := by
    intro i
    by_cases h : (B i).Nonempty
    · obtain ⟨p, hp, hpmax⟩ := (B i).exists_max_image (fun j => (s j).2) h
      exact ⟨p, Or.inr ⟨hp, hpmax⟩⟩
    · exact ⟨i, Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp h, rfl⟩⟩
  choose P hP using hP
  let R := V.filter fun i => B i = ∅
  let C := fun j => V.filter fun i => B i ≠ ∅ ∧ P i = j
  have hR : R ⊆ V := Finset.filter_subset _ _
  have hpar : ∀ i ∈ V, B i ≠ ∅ → P i ∈ B i ∧ ∀ k ∈ B i, (s k).2 ≤ (s (P i)).2 := by
    intro i hi he
    exact (hP i).resolve_left (fun h => he h.1)
  have hC : ∀ j, ∀ i ∈ C j, i ∈ V ∧ j ∈ V ∧ (s j).2 < (s i).2 ∧
      (witness (s i) (w i) ∩ witness (s j) (w j)).Nonempty ∧
      ∀ k ∈ B i, (s k).2 ≤ (s j).2 := by
    intro j i hi
    obtain ⟨hiV, he, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hpi, hpmax⟩ := hpar i hiV he
    rw [hp] at hpi hpmax
    obtain ⟨hjV, hy, hh⟩ := Finset.mem_filter.mp hpi
    exact ⟨hiV, hjV, hy, hh, hpmax⟩
  have hdisC : ∀ j, (↑(C j) : Set (Fin n)).Pairwise fun i k =>
      Disjoint (witness (s i) (w i)) (witness (s k) (w k)) := by
    intro j i hi k hk hik
    apply Set.disjoint_left.mpr
    intro p hpi hpk
    wlog hy : (s k).2 ≤ (s i).2 generalizing i k
    · exact this hk hi hik.symm hpk hpi (le_of_not_ge hy)
    have hci := hC j i hi
    have hck := hC j k hk
    have hov := overlap_geometry ho V w hw hb hc hci.1 hck.1 hik hy ⟨p, hpi, hpk⟩
    have hkB : k ∈ B i := Finset.mem_filter.mpr ⟨hck.1, hov.2.1, ⟨p, hpi, hpk⟩⟩
    exact (not_le_of_gt hck.2.2.1) (hci.2.2.2.2 k hkB)
  have hstrip : ∀ j, (↑(C j) : Set (Fin n)).Pairwise fun i k =>
      Disjoint (Ioo ((s i).1 + (s i).2) ((s i).1 + (s i).2 + w i))
        (Ioo ((s k).1 + (s k).2) ((s k).1 + (s k).2 + w k)) := by
    intro j i hi k hk hik
    wlog hy : (s k).2 ≤ (s i).2 generalizing i k
    · exact (this hk hi hik.symm (le_of_not_ge hy)).symm
    have hci := hC j i hi
    have hck := hC j k hk
    have hd : (s i).2 - (s k).2 < w i / 2 := by
      obtain ⟨p, hp, hpj⟩ := hci.2.2.2.1
      linarith [hp.1, hpj.2.1, hck.2.2.1]
    exact strips_disjoint ho (hw i hci.1) (hw k hck.1) (hb i hci.1) hy hd
      (hdisC j hi hk hik)
  have hsumC : ∀ j ∈ V, ∑ i ∈ C j, (w i) ^ 2 ≤ (w j) ^ 2 / 2 := by
    intro j hj
    have hsum := interval_square_sum (C j) (fun i => (s i).1 + (s i).2) w
      ((s j).1 + (s j).2) ((s j).1 + (s j).2 + w j) (by linarith [hw j hj])
      (fun i hi => hw i (hC j i hi).1) (by
        intro i hi
        have hci := hC j i hi
        have hij : i ≠ j := by intro h; subst i; exact lt_irrefl _ hci.2.2.1
        have hg := overlap_geometry ho V w hw hb hc hci.1 hj hij hci.2.2.1.le hci.2.2.2.1
        exact ⟨hg.2.2.2.1, by linarith [hg.2.2.1, hg.2.2.2.2.1]⟩)
      (hstrip j)
    simpa only [add_sub_cancel_left] using hsum
  have hnon : ∑ j ∈ V, ∑ i ∈ C j, (w i) ^ 2 =
      ∑ i ∈ V.filter (fun i => B i ≠ ∅), (w i) ^ 2 := by
    simp only [C, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : B i = ∅
    · simp [h]
    · have hpV : P i ∈ V := (Finset.mem_filter.mp (hpar i hi h).1).1
      simp [h, hpV, eq_comm]
  have hsplit : (∑ i ∈ V, (w i) ^ 2) =
      (∑ i ∈ R, (w i) ^ 2) + ∑ i ∈ V.filter (fun i => B i ≠ ∅), (w i) ^ 2 := by
    exact (Finset.sum_filter_add_sum_filter_not V (fun i => B i = ∅) (fun i => (w i) ^ 2)).symm
  have hsum := Finset.sum_le_sum hsumC
  rw [hnon, ← Finset.sum_div] at hsum
  refine ⟨R, hR, ?_, by linarith⟩
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro p hpi hpj
  wlog hy : (s j).2 ≤ (s i).2 generalizing i j
  · exact this hj hi hij.symm hpj hpi (le_of_not_ge hy)
  have hiV := hR hi
  have hjV := hR hj
  have hg := overlap_geometry ho V w hw hb hc hiV hjV hij hy ⟨p, hpi, hpj⟩
  have hjB : j ∈ B i := Finset.mem_filter.mpr ⟨hjV, hg.2.1, ⟨p, hpi, hpj⟩⟩
  rw [(Finset.mem_filter.mp hi).2] at hjB
  exact Finset.notMem_empty j hjB

private lemma witness_square_sum {n : ℕ} {s : Fin n → PackingPoint}
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    (V : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i ∈ V, 0 < w i)
    (hunit : ∀ i ∈ V, (s i).1 + 2 * w i ≤ 1)
    (hb : ∀ i ∈ V, ∀ j, j < i → (s j).2 ≤ (s i).2 → (s i).1 + 2 * w i ≤ (s j).1)
    (hc : ∀ i ∈ V, ∃ k, k < i ∧ (s k).1 = (s i).1 + w i ∧ (s i).2 < (s k).2 ∧
      ∀ j, j < i → (s j).1 ≤ (s k).1 → (s k).2 ≤ (s j).2) :
    ∑ i ∈ V, (w i) ^ 2 ≤ 10 := by
  classical
  obtain ⟨R, hRV, hdis, hsum⟩ := witness_forest ho V w hw hb hc
  let Q : Fin n → Set PackingPoint := fun i =>
    Ioo ((s i).1 + w i / 2) ((s i).1 + w i) ×ˢ Ioo ((s i).2 - w i / 2) (s i).2
  have hQ : ∀ i, Q i ⊆ witness (s i) (w i) := by
    intro i p hp
    exact ⟨hp.2.1, hp.2.2, by linarith [hp.1.1, hp.2.1], hp.1.2⟩
  have hdisQ : (↑R : Set (Fin n)).PairwiseDisjoint Q := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hQ i) (hQ j)
  have hmeas : ∀ i ∈ R, MeasurableSet (Q i) := fun _ _ => measurableSet_Ioo.prod measurableSet_Ioo
  have harea : ∀ i ∈ R, area (Q i) = (w i) ^ 2 / 4 := by
    intro i hi
    have hiV := hRV hi
    have hx := (hs i).1
    have hy := (hs i).2
    have hwi := hw i hiV
    have hui := hunit i hiV
    dsimp [Q]
    rw [area_open_box _ _ _ _ (by linarith [hx.1]) (by linarith)
      (by linarith) (by linarith [hx.1, hy.1]) (by linarith) (by linarith [hy.2])]
    ring
  have hcont : (⋃ i ∈ R, Q i) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 4 : ℝ) 1 := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
    have hiV := hRV hi
    have hx := (hs i).1
    have hy := (hs i).2
    have hwi := hw i hiV
    have hui := hunit i hiV
    exact ⟨⟨by linarith [hpi.1.1, hx.1], by linarith [hpi.1.2]⟩,
      ⟨by linarith [hpi.2.1, hx.1, hy.1], hpi.2.2.trans_le hy.2⟩⟩
  have hsumarea : (∑ i ∈ R, (w i) ^ 2) / 4 ≤ 5 / 4 := by
    calc
      (∑ i ∈ R, (w i) ^ 2) / 4 = ∑ i ∈ R, area (Q i) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi => (harea i hi).symm
      _ = area (⋃ i ∈ R, Q i) := (measureReal_biUnion_finset hdisQ hmeas).symm
      _ ≤ area (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 4 : ℝ) 1) := area_mono hcont
      _ = 5 / 4 := by rw [area_open_box] <;> norm_num
  linarith

private lemma tile_partition {n : ℕ} (s : Fin n → PackingPoint)
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (hz : ∃ i, s i = (0, 0)) : ∑ i, area (tile s i) = 1 := by
  classical
  have hd : Pairwise fun i j => Disjoint (tile s i) (tile s j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    wlog h : i < j generalizing i j
    · exact this hij.symm hpj hpi (lt_of_le_of_ne (le_of_not_gt h) hij.symm)
    rcases hpj.2.2.2.2 i h with hx | hy
    · exact (not_le_of_gt hpi.1) hx
    · exact (not_le_of_gt hpi.2.2.1) hy
  have hu : (⋃ i, tile s i) = square := by
    apply Set.Subset.antisymm
    · exact iUnion_subset (tile_subset s hs)
    · intro p hp
      let J : Finset (Fin n) := Finset.univ.filter fun i => (s i).1 < p.1 ∧ (s i).2 < p.2
      have hJ : J.Nonempty := by
        obtain ⟨k, hk⟩ := hz
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [hk] using And.intro hp.1.1 hp.2.1
      obtain ⟨i, hi, hmin⟩ := J.exists_min_image id hJ
      have his := (Finset.mem_filter.mp hi).2
      apply mem_iUnion.mpr
      refine ⟨i, his.1, hp.1.2, his.2, hp.2.2, ?_⟩
      intro j hj
      by_cases hx : p.1 ≤ (s j).1
      · exact Or.inl hx
      · right
        by_contra hy
        have hjJ : j ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_not_ge hx, lt_of_not_ge hy⟩
        exact (not_le_of_gt hj) (hmin j hjJ)
  change (∑ i, planeMeasure.real (tile s i)) = 1
  rw [← measureReal_iUnion_fintype hd (tile_measurable s), hu]
  exact area_square

private lemma cut_area_estimate {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) (i : Fin n) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hx : area (rightPart (tile s i) ((s i).1 + w)) ≤ 2 * PackingArea (s i) (t i))
    (hy : area ((tile s i) ∩ {p | (s i).2 + h < p.2}) ≤ 2 * PackingArea (s i) (t i)) :
    area (tile s i) ≤ 10 * PackingArea (s i) (t i) + w * h / (6 / 5 : ℝ) ^ 30 := by
  let E := tile s i ∩ {p : PackingPoint | p.1 ≤ (s i).1 + w ∧ p.2 ≤ (s i).2 + h}
  have hcover : tile s i ⊆ E ∪
      (rightPart (tile s i) ((s i).1 + w) ∪ (tile s i ∩ {p | (s i).2 + h < p.2})) := by
    intro p hp
    by_cases hx' : p.1 ≤ (s i).1 + w
    · by_cases hy' : p.2 ≤ (s i).2 + h
      · exact Or.inl ⟨hp, hx', hy'⟩
      · exact Or.inr (Or.inr ⟨hp, lt_of_not_ge hy'⟩)
    · exact Or.inr (Or.inl ⟨hp, lt_of_not_ge hx'⟩)
  have he := area_geometric_bound E (s i).1 (s i).2 w h (PackingArea (s i) (t i)) (6 / 5)
    hw hh.le (rectangle_area_nonneg ht i) (by norm_num)
    (by intro p hp; exact ⟨hp.1.1, hp.2.1, hp.1.2.2.1, hp.2.2⟩)
    (fun p hp => tile_point_bound ht hp.1) 30
  have he' : area E ≤ 6 * PackingArea (s i) (t i) + w * h / (6 / 5 : ℝ) ^ 30 := by
    convert he using 1
    ring
  have hm := area_union_bound hcover
  have hu := area_union_le (rightPart (tile s i) ((s i).1 + w))
    (tile s i ∩ {p | (s i).2 + h < p.2})
  linarith only [he', hm, hu, hx, hy]

private lemma tile_guarantee {n : ℕ} (s t : Fin n → PackingPoint)
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (hz : ∃ i, s i = (0, 0))
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    (ht : NumericalPacking s t) : (0.09121 : ℝ) ≤ ∑ i, PackingArea (s i) (t i) := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter fun i =>
    5 * PackingArea (s i) (t i) < area (tile s i)
  have hcut : ∀ i, ∃ k, i ∈ V →
      k < i ∧ (s i).1 < (s k).1 ∧ (s i).2 < (s k).2 ∧
      (∀ j, j < i → (s j).1 ≤ (s k).1 → (s k).2 ≤ (s j).2) ∧
      area (rightPart (tile s i) (s k).1) ≤ 2 * PackingArea (s i) (t i) ∧
      (s i).1 + 2 * ((s k).1 - (s i).1) ≤ 1 ∧
      (∀ j, j < i → (s j).2 ≤ (s i).2 →
        (s i).1 + 2 * ((s k).1 - (s i).1) ≤ (s j).1) := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨k, hk⟩ := horizontal_cut s t hs ht i (Finset.mem_filter.mp hi).2
      exact ⟨k, fun _ => hk⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose k hk using hcut
  let s' : Fin n → PackingPoint := fun i => (s i).swap
  let t' : Fin n → PackingPoint := fun i => (t i).swap
  have hs' : ∀ i, (s' i).1 ∈ Icc (0 : ℝ) 1 ∧ (s' i).2 ∈ Icc (0 : ℝ) 1 :=
    fun i => ⟨(hs i).2, (hs i).1⟩
  have ho' : ∀ i j, i < j → (s' j).1 + (s' j).2 ≤ (s' i).1 + (s' i).2 := by
    intro i j hij
    simpa [s', add_comm] using ho i j hij
  have ht' : NumericalPacking s' t' := packing_swap ht
  have har' : ∀ i, PackingArea (s' i) (t' i) = PackingArea (s i) (t i) := by
    intro i
    simp [s', t', PackingArea, mul_comm]
  have hat' : ∀ i, area (tile s' i) = area (tile s i) := by
    intro i
    change area (tile (fun j => (s j).swap) i) = area (tile s i)
    rw [tile_swap, area_swap]
  have hcut' : ∀ i, ∃ l, i ∈ V →
      l < i ∧ (s' i).1 < (s' l).1 ∧ (s' i).2 < (s' l).2 ∧
      (∀ j, j < i → (s' j).1 ≤ (s' l).1 → (s' l).2 ≤ (s' j).2) ∧
      area (rightPart (tile s' i) (s' l).1) ≤ 2 * PackingArea (s' i) (t' i) ∧
      (s' i).1 + 2 * ((s' l).1 - (s' i).1) ≤ 1 ∧
      (∀ j, j < i → (s' j).2 ≤ (s' i).2 →
        (s' i).1 + 2 * ((s' l).1 - (s' i).1) ≤ (s' j).1) := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨l, hl⟩ := horizontal_cut s' t' hs' ht' i (by
        rw [har', hat']
        exact (Finset.mem_filter.mp hi).2)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose l hl using hcut'
  let w : Fin n → ℝ := fun i => (s (k i)).1 - (s i).1
  let h : Fin n → ℝ := fun i => (s' (l i)).1 - (s' i).1
  have hw : ∀ i ∈ V, 0 < w i := fun i hi => sub_pos.mpr (hk i hi).2.1
  have hh : ∀ i ∈ V, 0 < h i := fun i hi => sub_pos.mpr (hl i hi).2.1
  have hws : ∑ i ∈ V, (w i) ^ 2 ≤ 10 :=
    witness_square_sum hs ho V w hw
      (fun i hi => (hk i hi).2.2.2.2.2.1)
      (fun i hi => (hk i hi).2.2.2.2.2.2) (by
        intro i hi
        exact ⟨k i, (hk i hi).1, by dsimp [w]; ring,
          (hk i hi).2.2.1, (hk i hi).2.2.2.1⟩)
  have hhs : ∑ i ∈ V, (h i) ^ 2 ≤ 10 :=
    witness_square_sum hs' ho' V h hh
      (fun i hi => (hl i hi).2.2.2.2.2.1)
      (fun i hi => (hl i hi).2.2.2.2.2.2) (by
        intro i hi
        exact ⟨l i, (hl i hi).1, by dsimp [h]; ring,
          (hl i hi).2.2.1, (hl i hi).2.2.2.1⟩)
  have hprod : ∑ i ∈ V, w i * h i ≤ 10 := by
    have hsum := Finset.sum_le_sum (s := V) (f := fun i => 2 * w i * h i)
      (g := fun i => (w i) ^ 2 + (h i) ^ 2) (fun i _ => by nlinarith [sq_nonneg (w i - h i)])
    rw [Finset.sum_add_distrib] at hsum
    simp_rw [mul_assoc] at hsum
    rw [← Finset.mul_sum] at hsum
    linarith
  have hiest : ∀ i, area (tile s i) ≤ 10 * PackingArea (s i) (t i) +
      if i ∈ V then w i * h i / (6 / 5 : ℝ) ^ 30 else 0 := by
    intro i
    by_cases hi : i ∈ V
    · rw [ite_eq_left hi]
      apply cut_area_estimate ht i (hw i hi) (hh i hi)
      · simpa [w] using (hk i hi).2.2.2.2.1
      · have he : rightPart (tile s' i) (s' (l i)).1 =
            Prod.swap ⁻¹' (tile s i ∩ {p | (s i).2 + h i < p.2}) := by
          change rightPart (tile (fun j => (s j).swap) i) (s' (l i)).1 = _
          rw [tile_swap]
          ext p
          simp [rightPart, h, s']
        have hb := (hl i hi).2.2.2.2.1
        rw [he, area_swap, har'] at hb
        exact hb
    · rw [ite_eq_right hi, add_zero]
      have hb : area (tile s i) ≤ 5 * PackingArea (s i) (t i) := by
        exact le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      linarith [rectangle_area_nonneg ht i]
  have hsumm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hiest i)
  rw [tile_partition s hs hz, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumm
  have hsumif : (∑ i, if i ∈ V then w i * h i / (6 / 5 : ℝ) ^ 30 else 0) =
      (∑ i ∈ V, w i * h i) / (6 / 5 : ℝ) ^ 30 := by
    rw [Finset.sum_div, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hsumif] at hsumm
  have hbound := div_le_div_of_nonneg_right hprod (by positivity : 0 ≤ (6 / 5 : ℝ) ^ 30)
  have hnum : (10 : ℝ) / (6 / 5 : ℝ) ^ 30 < 1 - 10 * (0.09121 : ℝ) := by norm_num
  linarith

private lemma numerical_exists {n : ℕ} (s : Fin n → PackingPoint)
    (hs : ∀ i, (s i).1 ∈ Icc (0 : ℝ) 1 ∧ (s i).2 ∈ Icc (0 : ℝ) 1)
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2) :
    ∃ t, NumericalPacking s t := by
  have he : ∀ i, ∃ q, NumericalAdmissible s i q ∧
      ∀ r, NumericalAdmissible s i r → PackingArea (s i) r ≤ PackingArea (s i) q := by
    intro i
    let K := {q : PackingPoint | NumericalAdmissible s i q}
    have hK : K = (Icc (s i).1 1 ×ˢ Icc (s i).2 1) ∩
        (⋂ j, ⋂ (_ : j < i), {q : PackingPoint | q.1 ≤ (s j).1 ∨ q.2 ≤ (s j).2}) := by
      ext q
      simp only [K, NumericalAdmissible, PackingCorner, mem_inter_iff, mem_prod,
        mem_Icc, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, b, c, d⟩, e⟩
        exact ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩
      · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩
        exact ⟨⟨a, b, c, d⟩, e⟩
    have hcompact : IsCompact K := by
      rw [hK]
      exact (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          (isClosed_le continuous_fst continuous_const).union
            (isClosed_le continuous_snd continuous_const))
    have hnon : K.Nonempty := by
      refine ⟨s i, ⟨le_refl _, (hs i).1.2, le_refl _, (hs i).2.2⟩, fun j hj => ?_⟩
      by_cases hx : (s i).1 ≤ (s j).1
      · exact Or.inl hx
      · exact Or.inr (by have h := ho j i hj; linarith)
    have hcont : Continuous (fun q : PackingPoint => PackingArea (s i) q) :=
      (continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const)
    obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hnon hcont.continuousOn
    exact ⟨q, hq, fun r hr => hmax hr⟩
  choose t ht using he
  exact ⟨t, ht⟩

private lemma tile_interiors_disjoint {n : ℕ} {s t : Fin n → PackingPoint}
    (ht : NumericalPacking s t) : Pairwise fun i j =>
      Disjoint (PackingRectangle (s i) (t i)) (PackingRectangle (s j) (t j)) := by
  intro i j hij
  wlog ho : j < i generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt ho) hij)).symm
  apply (tile_disjoint_quadrant (ht i).1 ho).mono_right
  intro p hp
  exact ⟨hp.1.1, hp.2.1⟩

private lemma later_anchor_not_inside {n : ℕ} {s : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    {i j : Fin n} (hij : i ≤ j) (q : PackingPoint) :
    s j ∉ PackingRectangle (s i) q := by
  intro hj
  rcases hij.eq_or_lt with h | h
  · subst j
    exact lt_irrefl _ hj.1.1
  · have hd := ho i j h
    linarith [hj.1.1, hj.2.1]

private lemma tile_empty_rectangles {n : ℕ} {s t : Fin n → PackingPoint}
    (ho : ∀ i j, i < j → (s j).1 + (s j).2 ≤ (s i).1 + (s i).2)
    (ht : NumericalPacking s t) (i j : Fin n) : s j ∉ PackingRectangle (s i) (t i) := by
  rcases lt_or_ge j i with hj | hj
  · intro h
    rcases (ht i).1.2 j hj with hx | hy
    · exact (not_lt_of_ge hx) h.1.2
    · exact (not_lt_of_ge hy) h.2.2
  · exact later_anchor_not_inside ho hj (t i)

private lemma packing_total_area {n : ℕ} {s t : Fin n → PackingPoint}
    (hc : ∀ i, PackingCorner (s i) (t i))
    (hd : Pairwise fun i j =>
      Disjoint (PackingRectangle (s i) (t i)) (PackingRectangle (s j) (t j))) :
    volume.real (⋃ i, Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2) =
      ∑ i, PackingArea (s i) (t i) := by
  let R i := PackingRectangle (s i) (t i)
  let C i := Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2
  have hae (i : Fin n) : R i =ᵐ[volume] C i := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hUnion : (⋃ i, R i) =ᵐ[volume] (⋃ i, C i) := by
    filter_upwards [ae_all_iff.mpr hae] with p hp
    simp only [Set.mem_iUnion]
    exact exists_congr hp
  have hfinite (i : Fin n) : volume (R i) ≠ ⊤ := by
    change volume (Ioo (s i).1 (t i).1 ×ˢ Ioo (s i).2 (t i).2) ≠ ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    finiteness
  change volume.real (⋃ i, C i) = _
  rw [← measureReal_congr hUnion, measureReal_iUnion_fintype hd
    (fun _ => measurableSet_Ioo.prod measurableSet_Ioo) hfinite]
  apply Finset.sum_congr rfl
  intro i _
  change volume.real (Ioo _ _ ×ˢ Ioo _ _) = _
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioo_of_le (hc i).1, Real.volume_real_Ioo_of_le (hc i).2.2.1]
  rfl

/-- A finite family of anchors in the closed unit square that contains the origin admits
axis-parallel rectangles with union of Lebesgue area at least `0.09121`. Each anchor is the
lower-left corner of its rectangle. The open interiors are pairwise disjoint and contain
none of the anchors. Anchors may repeat, and rectangles may have zero area. -/
public theorem exists_unitSquare_packing_area_ge {n : ℕ} (s : Fin n → ℝ × ℝ)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hzero : (0, 0) ∈ range s) :
    ∃ t : Fin n → ℝ × ℝ,
      (∀ i, t i ∈ Icc (s i).1 1 ×ˢ Icc (s i).2 1) ∧
      (_root_.Pairwise fun i j =>
        Disjoint (Ioo (s i).1 (t i).1 ×ˢ Ioo (s i).2 (t i).2)
          (Ioo (s j).1 (t j).1 ×ˢ Ioo (s j).2 (t j).2)) ∧
      (∀ i j, s j ∉ Ioo (s i).1 (t i).1 ×ˢ Ioo (s i).2 (t i).2) ∧
      (0.09121 : ℝ) ≤ volume.real (⋃ i, Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2) := by
  let σ := Tuple.sortDesc (fun i => (s i).1 + (s i).2)
  let s' := s ∘ σ
  have horder : ∀ i j, i < j → (s' j).1 + (s' j).2 ≤ (s' i).1 + (s' i).2 :=
    fun _ _ hij => Tuple.antitone_sortDesc (fun i => (s i).1 + (s i).2) hij.le
  have hzero' : ∃ i, s' i = (0, 0) := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨σ.symm i, by simp [s', hi]⟩
  have hs' (i : Fin n) := hs (σ i)
  obtain ⟨t, ht⟩ := numerical_exists s' hs' horder
  have hc (i : Fin n) := (ht i).1.1
  have hdis := tile_interiors_disjoint ht
  refine ⟨t ∘ σ.symm, fun i => ?_, fun i j hij => ?_, fun i j => ?_, ?_⟩
  · simpa only [s', Function.comp_apply, Equiv.apply_symm_apply, PackingCorner,
      mem_prod, mem_Icc, and_assoc] using hc (σ.symm i)
  · simpa [s', PackingRectangle] using hdis (σ.symm.injective.ne hij)
  · simpa [s', PackingRectangle] using tile_empty_rectangles horder ht (σ.symm i) (σ.symm j)
  · let C i := Icc (s' i).1 (t i).1 ×ˢ Icc (s' i).2 (t i).2
    have hUnion : (⋃ i, C i) =
        ⋃ i, Icc (s i).1 ((t ∘ σ.symm) i).1 ×ˢ Icc (s i).2 ((t ∘ σ.symm) i).2 := by
      rw [← σ.symm.surjective.iUnion_comp C]
      simp [C, s']
    rw [← hUnion, packing_total_area hc hdis]
    exact tile_guarantee s' t hs' hzero' horder ht

end AnchoredRectanglePacking
