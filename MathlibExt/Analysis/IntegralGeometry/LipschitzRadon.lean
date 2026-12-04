/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.IntegralGeometry.RadonTransform

import MathlibExt.Analysis.IntegralGeometry.RadonLineAgreement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A planar set with Lipschitz section lengths in every direction

This copies the construction from this repository's formalization of Jonas Azzam,
Jonathan Hickman and Sean Li's paper *Some remarks on the Lipschitz regularity
of Radon transforms* (arXiv:1609.06619v1, Theorem 1, p. 1),
`FormalizedPapers/Analysis/AzzamHickmanLi2016/RadonRegularity/Existence.lean`.
The producer of the supplied legacy proof is unverified.
-/

namespace MetaMathlibExt

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

private noncomputable def lineSectionLength (E : Set (ℝ × ℝ)) (ω : ℝ × ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume {s : ℝ | (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ E}

namespace Construction

noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev Plane := ℝ × ℝ

private def coord (p : Plane) : Fin 3 → ℝ := ![p.1, p.2, -p.1 - p.2]

private def vertex : Fin 3 → Plane := ![(-2, 1), (1, -2), (1, 1)]

private def orient (e : Bool) : ℝ := if e then 1 else -1

private def triangle (e : Bool) (c : Plane) (r : ℝ) : Set Plane :=
  {p | ∀ i : Fin 3, if e then coord p i - coord c i < r
    else -(coord p i - coord c i) ≤ r}

private def footCenter (e : Bool) (c : Plane) (a r : ℝ) (k : Fin 3) : Plane :=
  c + (orient e * (a + r)) • vertex k

private def foot (e : Bool) (c : Plane) (a r : ℝ) (k : Fin 3) : Set Plane :=
  triangle (!e) (footCenter e c a r k) r

private def cell (e : Bool) (c : Plane) (r : ℝ) : Set Plane :=
  triangle e c r \ (triangle (!e) c (2 * r / 7) ∪
    ⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k)

private def sectionSet (E : Set Plane) (m t : ℝ) : Set ℝ :=
  {s | (t + m * s, s) ∈ E}

private def sectionMeasure (E : Set Plane) (m t : ℝ) : ℝ≥0∞ :=
  volume (sectionSet E m t)

private def sectionValue (E : Set Plane) (m t : ℝ) : ℝ :=
  (sectionMeasure E m t).toReal

private lemma coord_add (p q : Plane) (i : Fin 3) : coord (p + q) i = coord p i + coord q i := by
  fin_cases i <;> simp [coord]
  ring

private lemma coord_smul (a : ℝ) (p : Plane) (i : Fin 3) : coord (a • p) i = a * coord p i := by
  fin_cases i <;> simp [coord]
  ring

private lemma coord_vertex (i k : Fin 3) : coord (vertex k) i = if i = k then -2 else 1 := by
  fin_cases i <;> fin_cases k <;> norm_num [coord, vertex]

private lemma coord_sum (p : Plane) : coord p 0 + coord p 1 + coord p 2 = 0 := by
  simp [coord]

private lemma orient_not (e : Bool) : orient (!e) = -orient e := by
  cases e <;> norm_num [orient]

private lemma triangle_upper {e : Bool} {c p : Plane} {r : ℝ}
    (hp : p ∈ triangle e c r) (i : Fin 3) :
    orient e * (coord p i - coord c i) ≤ r := by
  cases e
  · simpa [triangle, orient] using hp i
  · simpa [orient] using (hp i).le

private lemma triangle_lower {e : Bool} {c p : Plane} {r : ℝ}
    (hp : p ∈ triangle e c r) (i : Fin 3) :
    -2 * r ≤ orient e * (coord p i - coord c i) := by
  have h0 := triangle_upper hp 0
  have h1 := triangle_upper hp 1
  have h2 := triangle_upper hp 2
  have hs : orient e * (coord p 0 - coord c 0) +
      orient e * (coord p 1 - coord c 1) +
      orient e * (coord p 2 - coord c 2) = 0 := by
    rw [← mul_add, ← mul_add]
    have := coord_sum p
    have := coord_sum c
    convert mul_zero (orient e) using 2
    linarith
  fin_cases i <;> norm_num [coord] at * <;> linarith

private lemma continuous_coord (i : Fin 3) : Continuous (fun p : Plane => coord p i) := by
  fin_cases i <;> dsimp [coord] <;> fun_prop

private lemma measurable_triangle (e : Bool) (c : Plane) (r : ℝ) :
    MeasurableSet (triangle e c r) := by
  unfold triangle
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  cases e
  · exact measurableSet_le ((continuous_coord i).sub continuous_const).neg.measurable
      measurable_const
  · exact measurableSet_lt ((continuous_coord i).sub continuous_const).measurable measurable_const

private lemma measurable_foot (e : Bool) (c : Plane) (a r : ℝ) (k : Fin 3) :
    MeasurableSet (foot e c a r k) := measurable_triangle _ _ _

private lemma measurable_cell (e : Bool) (c : Plane) (r : ℝ) :
    MeasurableSet (cell e c r) :=
  (measurable_triangle _ _ _).diff ((measurable_triangle _ _ _).union
    (MeasurableSet.iUnion fun _ => measurable_foot _ _ _ _ _))

private lemma measurable_section {E : Set Plane} (hE : MeasurableSet E) (m t : ℝ) :
    MeasurableSet (sectionSet E m t) := by
  exact hE.preimage (show Measurable (fun s : ℝ => (t + m * s, s)) by fun_prop)

private lemma triangle_subset_next (e : Bool) (c : Plane) {a r : ℝ} (hr : 0 < r) :
    triangle e c a ⊆ triangle (!e) c (2 * a + 3 * r) := by
  intro p hp i
  have h := triangle_lower hp i
  cases e <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true, orient] at * <;> linarith

private lemma foot_coord (e : Bool) (c : Plane) (a r : ℝ) (i k : Fin 3) :
    coord (footCenter e c a r k) i = coord c i +
      orient e * (a + r) * (if i = k then -2 else 1) := by
  simp [footCenter, coord_add, coord_smul, coord_vertex]

private lemma foot_subset_next (e : Bool) (c : Plane) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (k : Fin 3) : foot e c a r k ⊆ triangle (!e) c (2 * a + 3 * r) := by
  intro p hp i
  have hi := hp i
  change (if !e then coord p i - coord (footCenter e c a r k) i < r
    else -(coord p i - coord (footCenter e c a r k) i) ≤ r) at hi
  rw [foot_coord] at hi
  by_cases hik : i = k
  · subst i
    simp only [ite_true] at hi
    cases e <;> simp [orient] at * <;> linarith
  · simp only [hik, ite_false] at hi
    cases e <;> simp [orient] at * <;> linarith

private lemma triangle_disjoint_foot (e : Bool) (c : Plane) (a r : ℝ) (k : Fin 3) :
    Disjoint (triangle e c a) (foot e c a r k) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ k := by
    fin_cases k
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have h1 := hp i
  have h2 := hq i
  change (if !e then coord p i - coord (footCenter e c a r k) i < r
    else -(coord p i - coord (footCenter e c a r k) i) ≤ r) at h2
  rw [foot_coord] at h2
  simp only [hi, ite_false] at h2
  cases e <;> simp [orient] at h1 h2 <;> linarith

private lemma feet_disjoint (e : Bool) (c : Plane) {a r : ℝ} (ha : 0 < a) :
    Pairwise (fun k l => Disjoint (foot e c a r k) (foot e c a r l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h : ∀ i : Fin 3, orient (!e) * (coord p i - coord c i) ≤ -a := by
    intro i
    have get (j : Fin 3) (hj : i ≠ j) (hz : p ∈ foot e c a r j) :
        orient (!e) * (coord p i - coord c i) ≤ -a := by
      have hu := triangle_upper hz i
      rw [foot_coord, ite_eq_right hj, mul_one, orient_not] at hu
      cases e <;> norm_num [orient] at * <;> linarith
    by_cases hik : i = k
    · exact get l (hik ▸ hkl) hq
    · exact get k hik hp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hp0 := coord_sum p
  have hc0 := coord_sum c
  have hs : orient (!e) * (coord p 0 - coord c 0) +
      orient (!e) * (coord p 1 - coord c 1) +
      orient (!e) * (coord p 2 - coord c 2) = 0 := by
    rw [← mul_add, ← mul_add]
    convert mul_zero (orient (!e)) using 2
    linarith
  linarith

private lemma triangle_coord_abs {e : Bool} {c p : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hp : p ∈ triangle e c r) (i : Fin 3) : |coord p i - coord c i| ≤ 2 * r := by
  have h1 := triangle_upper hp i
  have h2 := triangle_lower hp i
  cases e <;> norm_num [orient] at h1 h2 <;> rw [abs_le] <;> constructor <;> linarith

private lemma triangle_section_subset (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) (m t : ℝ) :
    sectionSet (triangle e c r) m t ⊆ Icc (c.2 - 2 * r) (c.2 + 2 * r) := by
  intro s hs
  have h := triangle_coord_abs hr hs 1
  simp only [coord, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private lemma triangle_section_le (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) (m t : ℝ) :
    sectionMeasure (triangle e c r) m t ≤ ENNReal.ofReal (4 * r) := by
  calc
    _ ≤ volume (Icc (c.2 - 2 * r) (c.2 + 2 * r)) :=
      measure_mono (triangle_section_subset e c hr m t)
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

private lemma triangle_section_finite (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) (m t : ℝ) :
    sectionMeasure (triangle e c r) m t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (triangle_section_le e c hr m t)

private lemma cell_section_le (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) (m t : ℝ) :
    sectionMeasure (cell e c r) m t ≤ ENNReal.ofReal (4 * r) :=
  (measure_mono (show sectionSet (cell e c r) m t ⊆ sectionSet (triangle e c r) m t
    from fun _ h => h.1)).trans (triangle_section_le e c hr m t)

private lemma cell_section_finite (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) (m t : ℝ) :
    sectionMeasure (cell e c r) m t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cell_section_le e c hr m t)

private lemma triangle_area_le (e : Bool) (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (triangle e c r) ≤ ENNReal.ofReal (16 * r ^ 2) := by
  have hs : triangle e c r ⊆
      Icc (c.1 - 2 * r) (c.1 + 2 * r) ×ˢ Icc (c.2 - 2 * r) (c.2 + 2 * r) := by
    intro p hp
    have h0 := triangle_coord_abs hr hp 0
    have h1 := triangle_coord_abs hr hp 1
    norm_num [coord, abs_le] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine (measure_mono hs).trans_eq ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ c.1 + 2 * r - (c.1 - 2 * r))]
  congr 1
  ring

private lemma sectionValue_nonneg (E : Set Plane) (m t : ℝ) : 0 ≤ sectionValue E m t :=
  ENNReal.toReal_nonneg

private lemma sectionSet_union (E F : Set Plane) (m t : ℝ) :
    sectionSet (E ∪ F) m t = sectionSet E m t ∪ sectionSet F m t := rfl

private lemma sectionSet_sdiff (E F : Set Plane) (m t : ℝ) :
    sectionSet (E \ F) m t = sectionSet E m t \ sectionSet F m t := rfl

private lemma sectionSet_iUnion {ι : Type*} (E : ι → Set Plane) (m t : ℝ) :
    sectionSet (⋃ i, E i) m t = ⋃ i, sectionSet (E i) m t := by
  ext s
  simp [sectionSet]

private lemma sectionValue_union {E F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint E F)
    {m t : ℝ} (hEfin : sectionMeasure E m t ≠ ∞) (hFfin : sectionMeasure F m t ≠ ∞) :
    sectionValue (E ∪ F) m t = sectionValue E m t + sectionValue F m t := by
  unfold sectionValue sectionMeasure
  rw [sectionSet_union, measure_union (show Disjoint (sectionSet E m t) (sectionSet F m t)
    from hd.preimage _) (measurable_section hF m t)]
  exact ENNReal.toReal_add hEfin hFfin

private lemma sectionValue_iUnion {ι : Type*} [Fintype ι] {E : ι → Set Plane}
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    {m t : ℝ} (hf : ∀ i, sectionMeasure (E i) m t ≠ ∞) :
    sectionValue (⋃ i, E i) m t = ∑ i, sectionValue (E i) m t := by
  unfold sectionValue sectionMeasure
  rw [sectionSet_iUnion]
  exact measureReal_iUnion_fintype (fun i j h => (hd h).preimage _)
    (fun i => measurable_section (hm i) m t) hf

private lemma cell_formula (e : Bool) (c : Plane) {r : ℝ} (hr : 0 < r) (m t : ℝ) :
    sectionValue (cell e c r) m t = sectionValue (triangle e c r) m t -
      sectionValue (triangle (!e) c (2 * r / 7)) m t -
      ∑ k : Fin 3, sectionValue (foot (!e) c (2 * r / 7) (r / 7) k) m t := by
  have hi : triangle (!e) c (2 * r / 7) ⊆ triangle e c r := by
    have h := triangle_subset_next (!e) c (a := 2 * r / 7) (by positivity : 0 < r / 7)
    simpa only [Bool.not_not, show 2 * (2 * r / 7) + 3 * (r / 7) = r by ring] using h
  have hj (k : Fin 3) : foot (!e) c (2 * r / 7) (r / 7) k ⊆ triangle e c r := by
    have h := foot_subset_next (!e) c (by positivity : 0 ≤ 2 * r / 7)
      (by positivity : 0 ≤ r / 7) k
    simpa only [Bool.not_not, show 2 * (2 * r / 7) + 3 * (r / 7) = r by ring] using h
  have hm : MeasurableSet (⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) :=
    MeasurableSet.iUnion fun _ => measurable_foot _ _ _ _ _
  have hjfin : sectionMeasure (⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) m t ≠ ∞ :=
    measure_ne_top_of_subset (fun s hs => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hs
      exact hj k hk) (triangle_section_finite e c hr.le m t)
  have hdis : Disjoint (triangle (!e) c (2 * r / 7))
      (⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) := by
    exact disjoint_iUnion_right.mpr fun k => triangle_disjoint_foot _ _ _ _ k
  have hsub : triangle (!e) c (2 * r / 7) ∪
      (⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) ⊆ triangle e c r :=
    union_subset hi (iUnion_subset hj)
  change volume.real (sectionSet (cell e c r) m t) = _
  rw [cell, sectionSet_sdiff, measureReal_sdiff (show sectionSet
      (triangle (!e) c (2 * r / 7) ∪ ⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) m t ⊆
      sectionSet (triangle e c r) m t from preimage_mono hsub)
    (measurable_section ((measurable_triangle _ _ _).union hm) m t)
    (triangle_section_finite e c hr.le m t)]
  change sectionValue (triangle e c r) m t - sectionValue
    (triangle (!e) c (2 * r / 7) ∪ ⋃ k : Fin 3, foot (!e) c (2 * r / 7) (r / 7) k) m t = _
  rw [sectionValue_union hm hdis (triangle_section_finite _ _ (by positivity) _ _) hjfin,
    sectionValue_iUnion (fun _ => measurable_foot _ _ _ _ _)
      (feet_disjoint _ _ (by positivity)) (fun _ => triangle_section_finite _ _ (by positivity)
        _ _)]
  ring

private def tent (r t : ℝ) : ℝ := max (3 * r - |t|) 0 / 2

private def LipBound (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ K * |x - y|

private lemma LipBound.add {K L : ℝ} {f g : ℝ → ℝ} (hf : LipBound K f) (hg : LipBound L g) :
    LipBound (K + L) (fun x => f x + g x) := by
  intro x y
  calc
    |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by congr 1; ring
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ K * |x - y| + L * |x - y| := add_le_add (hf x y) (hg x y)
    _ = _ := by ring

private lemma LipBound.sub {K L : ℝ} {f g : ℝ → ℝ} (hf : LipBound K f) (hg : LipBound L g) :
    LipBound (K + L) (fun x => f x - g x) := by
  intro x y
  calc
    |f x - g x - (f y - g y)| = |(f x - f y) - (g x - g y)| := by congr 1; ring
    _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ ≤ K * |x - y| + L * |x - y| := add_le_add (hf x y) (hg x y)
    _ = _ := by ring

private lemma LipBound.max {K : ℝ} {f g : ℝ → ℝ} (hf : LipBound K f) (hg : LipBound K g) :
    LipBound K (fun x => max (f x) (g x)) := by
  intro x y
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hf x y) (hg x y))

private lemma LipBound.min {K : ℝ} {f g : ℝ → ℝ} (hf : LipBound K f) (hg : LipBound K g) :
    LipBound K (fun x => min (f x) (g x)) := by
  intro x y
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hf x y) (hg x y))

private lemma LipBound.mono {K L : ℝ} {f : ℝ → ℝ} (hf : LipBound K f) (h : K ≤ L) : LipBound L f :=
  fun x y => (hf x y).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

private lemma lip_const (K c : ℝ) (hK : 0 ≤ K) : LipBound K (fun _ => c) := by
  intro x y
  simpa using mul_nonneg hK (abs_nonneg (x - y))

private lemma lip_affine (a b : ℝ) : LipBound |a| (fun x => a * x + b) := by
  intro x y
  rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]

private lemma LipBound.mul {K : ℝ} {f : ℝ → ℝ} (hf : LipBound K f) (a : ℝ) :
    LipBound (|a| * K) (fun x => a * f x) := by
  intro x y
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg a)).trans_eq (by ring)

private lemma LipBound.affine {K : ℝ} {f : ℝ → ℝ} (hf : LipBound K f) (a b : ℝ) :
    LipBound (K * |a|) (fun x => f (a * x + b)) := by
  intro x y
  have h := hf (a * x + b) (a * y + b)
  rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul] at h
  exact h.trans_eq (by ring)

private lemma LipBound.sum {ι : Type*} (s : Finset ι) {K : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, LipBound K (f i)) : LipBound (s.card * K) (fun x => ∑ i ∈ s, f i x) := by
  intro x y
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ s, (f i x - f i y)| ≤ ∑ i ∈ s, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, K * |x - y| := Finset.sum_le_sum fun i hi => hf i hi x y
    _ = _ := by simp; ring

private lemma LipBound.lipschitz {K : ℝ} {f : ℝ → ℝ} (hf : LipBound K f) :
    LipschitzWith (Real.toNNReal K) f := by
  exact LipschitzWith.of_dist_le' (by simpa only [Real.dist_eq] using (show ∀ x y,
    |f x - f y| ≤ K * |x - y| from hf))

private lemma lip_positivePart {K : ℝ} {f : ℝ → ℝ} (hf : LipBound K f) :
    LipBound K (fun x => max (f x) 0) := by
  intro x y
  exact (abs_max_sub_max_le_abs _ _ _).trans (hf x y)

private lemma lip_tent (r : ℝ) : LipBound (1 / 2) (tent r) := by
  intro x y
  unfold tent
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := (abs_max_sub_max_le_abs (3 * r - |x|) (3 * r - |y|) 0).trans
    (show |3 * r - |x| - (3 * r - |y|)| ≤ |x - y| by
      rw [show 3 * r - |x| - (3 * r - |y|) = |y| - |x| by ring]
      exact (abs_abs_sub_abs_le y x).trans_eq (abs_sub_comm y x))
  linarith

private lemma measure_affine_preimage (S : Set ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    volume {s : ℝ | a * s + b ∈ S} = ENNReal.ofReal |a|⁻¹ * volume S := by
  have he : {s : ℝ | a * s + b ∈ S} =
      (fun s : ℝ => a * s) ⁻¹' ((fun u : ℝ => u + b) ⁻¹' S) := rfl
  rw [he, Real.volume_preimage_mul_left ha, measure_preimage_add_right]
  rw [abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr ha)]

private def rotate (p : Plane) : Plane := (p.2, -p.1 - p.2)

private def unrotate (p : Plane) : Plane := (-p.1 - p.2, p.1)

private lemma rotate_unrotate (p : Plane) : rotate (unrotate p) = p := by
  ext <;> simp [rotate, unrotate]

private lemma section_rotate {E F : Set Plane} (h : ∀ p, p ∈ E ↔ rotate p ∈ F)
    {m : ℝ} (hm : m + 1 ≠ 0) (t : ℝ) :
    sectionMeasure E m t = ENNReal.ofReal |m + 1|⁻¹ *
      sectionMeasure F (-(m + 1)⁻¹) (-t / (m + 1)) := by
  have he : sectionSet E m t = {s : ℝ | -(m + 1) * s - t ∈
      sectionSet F (-(m + 1)⁻¹) (-t / (m + 1))} := by
    ext s
    change (t + m * s, s) ∈ E ↔ _
    rw [h]
    have hp : rotate (t + m * s, s) =
        (-t / (m + 1) + -(m + 1)⁻¹ * (-(m + 1) * s - t), -(m + 1) * s - t) := by
      ext <;> dsimp [rotate] <;> field_simp <;> ring
    rw [hp]
    rfl
  unfold sectionMeasure
  rw [he]
  simpa only [abs_neg, sub_eq_add_neg] using
    measure_affine_preimage (sectionSet F (-(m + 1)⁻¹) (-t / (m + 1))) (neg_ne_zero.mpr hm) (-t)

private lemma section_unrotate {E F : Set Plane} (h : ∀ p, p ∈ E ↔ unrotate p ∈ F)
    {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    sectionMeasure E m t = ENNReal.ofReal |m|⁻¹ *
      sectionMeasure F (-(m + 1) / m) (t / m) := by
  have he : sectionSet E m t = {s : ℝ | m * s + t ∈
      sectionSet F (-(m + 1) / m) (t / m)} := by
    ext s
    change (t + m * s, s) ∈ E ↔ _
    rw [h]
    have hp : unrotate (t + m * s, s) =
        (t / m + (-(m + 1) / m) * (m * s + t), m * s + t) := by
      ext <;> dsimp [unrotate] <;> field_simp <;> ring
    rw [hp]
    rfl
  unfold sectionMeasure
  rw [he, measure_affine_preimage _ hm]

private lemma triangle_rotate (e : Bool) (c p : Plane) (r : ℝ) :
    p ∈ triangle e c r ↔ rotate p ∈ triangle e (rotate c) r := by
  have hp : -p.2 - (-p.1 - p.2) = p.1 := by ring
  have hc : -c.2 - (-c.1 - c.2) = c.1 := by ring
  cases e <;> simp [triangle, coord, rotate, Fin.forall_fin_succ, hp, hc,
    and_comm, and_left_comm]

private lemma triangle_unrotate (e : Bool) (c p : Plane) (r : ℝ) :
    p ∈ triangle e c r ↔ unrotate p ∈ triangle e (unrotate c) r := by
  have h := triangle_rotate e (unrotate c) (unrotate p) r
  simpa only [rotate_unrotate] using h.symm

private lemma triangle_positive_slice (e : Bool) (c : Plane) (r : ℝ) {m : ℝ} (hm : 0 < m) (t : ℝ) :
    sectionValue (triangle e c r) m t =
      if e then max (min (c.2 + r) ((c.1 + r - t) / m) -
        (c.1 + c.2 - r - t) / (m + 1)) 0
      else max ((c.1 + c.2 + r - t) / (m + 1) -
        max (c.2 - r) ((c.1 - r - t) / m)) 0 := by
  have hm1 : 0 < m + 1 := by linarith
  cases e
  · have hs : sectionSet (triangle false c r) m t =
        Icc (max (c.2 - r) ((c.1 - r - t) / m)) ((c.1 + c.2 + r - t) / (m + 1)) := by
      ext s
      simp only [sectionSet, triangle, Bool.false_eq_true, ↓reduceIte, coord, neg_sub,
        tsub_le_iff_right, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, forall_const, mem_ofPred_eq,
        neg_add_rev, mem_Icc, sup_le_iff, div_le_iff₀ hm, le_div_iff₀ hm1]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨by linarith, by linarith, by nlinarith⟩
    change volume.real (sectionSet (triangle false c r) m t) = _
    rw [hs, Real.volume_real_Icc]
    rfl
  · have hs : sectionSet (triangle true c r) m t =
        Ioo ((c.1 + c.2 - r - t) / (m + 1)) (min (c.2 + r) ((c.1 + r - t) / m)) := by
      ext s
      simp only [sectionSet, triangle, ↓reduceIte, coord, Fin.forall_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
        forall_const, mem_ofPred_eq, neg_add_rev, mem_Ioo, div_lt_iff₀ hm1,
        lt_min_iff, lt_div_iff₀ hm]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨by nlinarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨by linarith, by linarith, by nlinarith⟩
    change volume.real (sectionSet (triangle true c r) m t) = _
    rw [hs, Real.volume_real_Ioo]
    rfl

private lemma triangle_positive_lip {m : ℝ} (hm : 0 < m) (e : Bool) (c : Plane) (r : ℝ) :
    LipBound (m⁻¹ + (m + 1)⁻¹) (sectionValue (triangle e c r) m) := by
  have hm1 : 0 < m + 1 := by linarith
  have hf (a b : ℝ) (hb : 0 < b) : LipBound b⁻¹ (fun t => (a - t) / b) := by
    have h := lip_affine (-b⁻¹) (a / b)
    simp only [abs_neg, abs_of_pos (inv_pos.mpr hb)] at h
    convert h using 1
    ext t
    ring
  cases e
  · have h := lip_positivePart ((hf (c.1 + c.2 + r) (m + 1) hm1).sub
      ((lip_const m⁻¹ (c.2 - r) (inv_nonneg.mpr hm.le)).max (hf (c.1 - r) m hm)))
    intro x y
    simpa only [triangle_positive_slice false c r hm, Bool.false_eq_true, ite_false,
      show (m + 1)⁻¹ + m⁻¹ = m⁻¹ + (m + 1)⁻¹ by ring] using h x y
  · have h := lip_positivePart (((lip_const m⁻¹ (c.2 + r) (inv_nonneg.mpr hm.le)).min
      (hf (c.1 + r) m hm)).sub (hf (c.1 + c.2 - r) (m + 1) hm1))
    intro x y
    simpa only [triangle_positive_slice true c r hm, ite_true] using h x y

private lemma triangle_generic_lip {m : ℝ} (hm : m ≠ 0) (hm1 : m + 1 ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : Bool) (c : Plane) (r : ℝ),
      LipBound K (sectionValue (triangle e c r) m) := by
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · rcases lt_or_gt_of_ne hm1 with hmn | hmp
    · let u := -(m + 1)⁻¹
      have hu : 0 < u := by dsimp [u]; exact neg_pos.mpr (inv_lt_zero.mpr hmn)
      let K := u⁻¹ + (u + 1)⁻¹
      have hK : 0 ≤ K := add_nonneg (inv_nonneg.mpr hu.le) (inv_nonneg.mpr (by linarith))
      refine ⟨|m + 1|⁻¹ * (K * |-(m + 1)⁻¹|), by positivity, ?_⟩
      intro e c r
      have h := ((triangle_positive_lip hu e (rotate c) r).affine (-(m + 1)⁻¹) 0).mul |m + 1|⁻¹
      simp only [abs_of_nonneg (inv_nonneg.mpr (abs_nonneg (m + 1)))] at h
      convert h using 1
      ext t
      unfold sectionValue
      rw [section_rotate (fun p => triangle_rotate e c p r) hm1,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      congr 2
      dsimp [u]
      congr 1
      ring
    · let u := -(m + 1) / m
      have hu : 0 < u := div_pos_of_neg_of_neg (neg_neg_of_pos hmp) hmneg
      let K := u⁻¹ + (u + 1)⁻¹
      have hK : 0 ≤ K := add_nonneg (inv_nonneg.mpr hu.le) (inv_nonneg.mpr (by linarith))
      refine ⟨|m|⁻¹ * (K * |m⁻¹|), by positivity, ?_⟩
      intro e c r
      have h := ((triangle_positive_lip hu e (unrotate c) r).affine m⁻¹ 0).mul |m|⁻¹
      simp only [abs_of_nonneg (inv_nonneg.mpr (abs_nonneg m))] at h
      convert h using 1
      ext t
      unfold sectionValue
      rw [section_unrotate (fun p => triangle_unrotate e c p r) hm,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      congr 2
      dsimp [u]
      congr 1
      ring
  · exact ⟨m⁻¹ + (m + 1)⁻¹, by positivity, triangle_positive_lip hmpos⟩

private lemma cell_generic_lip {K m : ℝ}
    (hK : ∀ (e : Bool) (c : Plane) (r : ℝ), LipBound K (sectionValue (triangle e c r) m))
    (e : Bool) (c : Plane) {r : ℝ} (hr : 0 < r) :
    LipBound (5 * K) (sectionValue (cell e c r) m) := by
  have h := ((hK e c r).sub (hK (!e) c (2 * r / 7))).sub
    (LipBound.sum (Finset.univ : Finset (Fin 3)) (fun k _ => hK (!(!e))
      (footCenter (!e) c (2 * r / 7) (r / 7) k) (r / 7)))
  intro x y
  simpa only [cell_formula e c hr, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    foot, show K + K + 3 * K = 5 * K by ring] using h x y

private lemma triangle_axis (e : Bool) (c : Plane) (r t : ℝ) :
    sectionValue (triangle e c r) 1 t = tent r (t - (c.1 - c.2)) := by
  cases e
  · have hs : sectionSet (triangle false c r) 1 t =
        Icc (max (c.2 - r) (c.1 - r - t)) ((c.1 + c.2 + r - t) / 2) := by
      ext s
      simp only [sectionSet, triangle, Bool.false_eq_true, ite_false, mem_ofPred_eq,
        Fin.forall_fin_succ, coord, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_succ, one_mul, mem_Icc, max_le_iff,
          Fin.forall_fin_zero]
      constructor
      · rintro ⟨h0, h1, h2, _⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨by linarith, by linarith, by linarith, trivial⟩
    change volume.real (sectionSet (triangle false c r) 1 t) = _
    rw [hs, Real.volume_real_Icc]
    unfold tent
    by_cases h : 0 ≤ t - (c.1 - c.2)
    · rw [abs_of_nonneg h, max_eq_left (by linarith : c.1 - r - t ≤ c.2 - r)]
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (by linarith : c.2 - r ≤ c.1 - r - t)]
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> ring
  · have hs : sectionSet (triangle true c r) 1 t =
        Ioo ((c.1 + c.2 - r - t) / 2) (min (c.2 + r) (c.1 + r - t)) := by
      ext s
      simp only [sectionSet, triangle, ite_true, mem_ofPred_eq,
        Fin.forall_fin_succ, coord, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_succ, one_mul, mem_Ioo, lt_min_iff,
          Fin.forall_fin_zero]
      constructor
      · rintro ⟨h0, h1, h2, _⟩
        exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h2, h0, h1⟩
        exact ⟨by linarith, by linarith, by linarith, trivial⟩
    change volume.real (sectionSet (triangle true c r) 1 t) = _
    rw [hs, Real.volume_real_Ioo]
    unfold tent
    by_cases h : 0 ≤ t - (c.1 - c.2)
    · rw [abs_of_nonneg h, min_eq_right (by linarith : c.1 + r - t ≤ c.2 + r)]
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> ring
    · rw [abs_of_neg (lt_of_not_ge h), min_eq_left (by linarith : c.2 + r ≤ c.1 + r - t)]
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> ring

private lemma lip_of_local {K : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hlocal : ∀ x, ∀ᶠ y in 𝓝 x, |f y - f x| ≤ K * |y - x|) : LipBound K f := by
  have hright (a b : ℝ) (hab : a ≤ b) : |f b - f a| ≤ K * (b - a) := by
    let s : Set ℝ := {x | |f x - f a| ≤ K * (x - a)}
    have hs : IsClosed (s ∩ Icc a b) :=
      (isClosed_le (hf.sub continuous_const).abs (by fun_prop)).inter isClosed_Icc
    have ha : a ∈ s := by simp [s]
    have hext : ∀ x ∈ s ∩ Ico a b, ∀ y ∈ Ioi x, (s ∩ Ioc x y).Nonempty := by
      intro x hx y hy
      have hev : ∀ᶠ z in 𝓝[>] x, |f z - f x| ≤ K * |z - x| :=
        nhdsWithin_le_nhds (hlocal x)
      obtain ⟨z, hz, hzxy⟩ := (hev.and (Ioc_mem_nhdsGT hy)).exists
      refine ⟨z, ?_, hzxy⟩
      change |f z - f a| ≤ K * (z - a)
      have hxa : |f x - f a| ≤ K * (x - a) := hx.1
      rw [abs_of_pos (sub_pos.mpr hzxy.1)] at hz
      calc
        |f z - f a| ≤ |f z - f x| + |f x - f a| := abs_sub_le _ _ _
        _ ≤ K * (z - x) + K * (x - a) := add_le_add hz hxa
        _ = _ := by ring
    exact hs.Icc_subset_of_forall_exists_gt ha hext ⟨hab, le_rfl⟩
  intro x y
  rcases le_total x y with h | h
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hright x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hright y x h

private lemma finite_lip_of_active {ι : Type*} (s : Finset ι) {K : ℝ} (hK : 0 ≤ K)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, LipBound K (f i))
    (active : ι → Set ℝ) (M : ℕ)
    (hcard : ∀ x, (s.filter (fun i => x ∈ active i)).card ≤ M)
    (hflat : ∀ i ∈ s, ∀ x, x ∉ active i → ∀ᶠ y in 𝓝 x, f i y = f i x) :
    LipBound (M * K) (fun x => ∑ i ∈ s, f i x) := by
  classical
  apply lip_of_local
  · exact continuous_finsetSum s (fun i hi => (hf i hi).lipschitz.continuous)
  intro x
  have he (i : ι) (hi : i ∈ s) :
      ∀ᶠ y in 𝓝 x, x ∉ active i → f i y = f i x := by
    by_cases hx : x ∈ active i
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hx))
    · exact (hflat i hi x hx).mono (fun _ h _ => h)
  have hev := (Filter.eventually_all_finset s).mpr he
  filter_upwards [hev] with y hy
  let a := s.filter (fun i => x ∈ active i)
  have heq : (∑ i ∈ s, (f i y - f i x)) = ∑ i ∈ a, (f i y - f i x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hnot : x ∉ active i := by
      intro hx
      exact hni (Finset.mem_filter.mpr ⟨hi, hx⟩)
    rw [hy i hi hnot, sub_self]
  rw [← Finset.sum_sub_distrib, heq]
  calc
    |∑ i ∈ a, (f i y - f i x)| ≤ ∑ i ∈ a, |f i y - f i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ a, K * |y - x| := Finset.sum_le_sum (fun i hi =>
      hf i (Finset.mem_filter.mp hi).1 y x)
    _ = (a.card : ℝ) * K * |y - x| := by simp; ring
    _ ≤ (M : ℝ) * K * |y - x| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x) hK) (abs_nonneg _)

private lemma lip_limit {K : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, LipBound K (f n)) (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    LipBound K g := by
  intro x y
  exact le_of_tendsto ((hg x).sub (hg y)).abs (Filter.Eventually.of_forall (fun n => hf n x y))

private def stage : ℕ → Bool
  | 0 => true
  | n + 1 => !(stage n)

private def radius (n : ℕ) : ℝ :=
  (if stage n then 3 / 7 else 1 / 2) * (1 / 2) ^ n

private def envelope : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * envelope n + 3 * radius n

private def centerSize (n : ℕ) : ℝ := envelope n + radius n

private def center (n : ℕ) (k : Fin 3) : Plane :=
  (orient (stage n) * centerSize n) • vertex k

private def carrier (n : ℕ) (k : Fin 3) : Set Plane :=
  triangle (!(stage n)) (center n k) (radius n)

private def piece (n : ℕ) (k : Fin 3) : Set Plane :=
  if stage n then carrier n k else cell (!(stage n)) (center n k) (radius n)

private def base : Set Plane := cell true 0 1

private def layer (n : ℕ) : Set Plane := ⋃ k : Fin 3, piece n k

private def candidate : Set Plane := base ∪ ⋃ n : ℕ, layer n

private lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  split <;> positivity

private lemma radius_le (n : ℕ) : radius n ≤ (1 / 2 : ℝ) ^ n := by
  unfold radius
  split <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

private lemma radius_le_one (n : ℕ) : radius n ≤ 1 :=
  (radius_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))

private lemma envelope_pos (n : ℕ) : 0 < envelope n := by
  induction n with
  | zero => norm_num [envelope]
  | succ n ih => dsimp [envelope]; linarith [radius_pos n]

private lemma envelope_growth (n : ℕ) : 2 * envelope n < envelope (n + 1) := by
  dsimp [envelope]
  linarith [radius_pos n]

private lemma envelope_pow (n : ℕ) : (2 : ℝ) ^ n ≤ envelope n := by
  induction n with
  | zero => norm_num [envelope]
  | succ n ih => rw [pow_succ]; linarith [envelope_growth n]

private lemma centerSize_pos (n : ℕ) : 0 < centerSize n := add_pos (envelope_pos n) (radius_pos n)

private lemma centerSize_growth (n : ℕ) : 2 * centerSize n < centerSize (n + 1) := by
  dsimp [centerSize, envelope]
  linarith [radius_pos n, radius_pos (n + 1)]

private lemma centerSize_mono : StrictMono centerSize := by
  apply strictMono_nat_of_lt_succ
  intro n
  linarith [centerSize_growth n, centerSize_pos n]

private lemma centerSize_gap {i j : ℕ} (hij : i < j) :
    (2 : ℝ) ^ i < centerSize j - centerSize i := by
  have h := centerSize_mono.monotone (Nat.succ_le_of_lt hij)
  have hg := centerSize_growth i
  have hp := envelope_pow i
  have hr := radius_pos i
  dsimp [centerSize] at *
  linarith

private lemma stage_pair (n : ℕ) : stage (2 * n) = true ∧ stage (2 * n + 1) = false := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h]
    simp only [stage, ih.1, Bool.not_false, Bool.not_true, and_self]

private lemma radius_pair (n : ℕ) :
    radius (2 * n) = (3 / 7 : ℝ) * (1 / 4) ^ n ∧
      radius (2 * n + 1) = (1 / 4 : ℝ) ^ (n + 1) := by
  have hs := stage_pair n
  simp only [radius, hs.1, hs.2, ite_true, Bool.false_eq_true, ite_false,
    pow_succ, pow_mul]
  norm_num
  ring

private lemma carrier_foot (n : ℕ) (k : Fin 3) :
    carrier n k = foot (stage n) 0 (envelope n) (radius n) k := by
  simp [carrier, foot, footCenter, center, centerSize]

private lemma piece_subset (n : ℕ) (k : Fin 3) : piece n k ⊆ carrier n k := by
  unfold piece
  split
  · exact subset_rfl
  · exact sdiff_subset

private lemma measurable_piece (n : ℕ) (k : Fin 3) : MeasurableSet (piece n k) := by
  unfold piece
  split
  · exact measurable_triangle _ _ _
  · exact measurable_cell _ _ _

private lemma measurable_layer (n : ℕ) : MeasurableSet (layer n) :=
  MeasurableSet.iUnion (measurable_piece n)

private lemma measurable_candidate : MeasurableSet candidate :=
  (measurable_cell _ _ _).union (MeasurableSet.iUnion measurable_layer)

private lemma envelope_triangle_mono {i j : ℕ} (hij : i ≤ j) :
    triangle (stage i) 0 (envelope i) ⊆ triangle (stage j) 0 (envelope j) := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
    exact ih.trans (triangle_subset_next _ _ (radius_pos j))

private lemma carrier_subset_envelope (n : ℕ) (k : Fin 3) :
    carrier n k ⊆ triangle (stage (n + 1)) 0 (envelope (n + 1)) := by
  rw [carrier_foot]
  exact foot_subset_next _ _ (envelope_pos n).le (radius_pos n).le k

private lemma carrier_pairwise :
    Pairwise (fun p q : ℕ × Fin 3 => Disjoint (carrier p.1 p.2) (carrier q.1 q.2)) := by
  intro p q hpq
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  dsimp
  rcases lt_trichotomy i j with h | h | h
  · have hs := (carrier_subset_envelope i k).trans (envelope_triangle_mono (Nat.succ_le_of_lt h))
    rw [carrier_foot j l]
    exact (triangle_disjoint_foot (stage j) 0 (envelope j) (radius j) l).mono_left hs
  · subst j
    have hkl : k ≠ l := by intro h; exact hpq (by simp [h])
    simp only [carrier_foot]
    exact feet_disjoint (stage i) 0 (envelope_pos i) hkl
  · have hs := (carrier_subset_envelope j l).trans (envelope_triangle_mono (Nat.succ_le_of_lt h))
    rw [carrier_foot i k]
    exact ((triangle_disjoint_foot (stage i) 0 (envelope i) (radius i) k).mono_left hs).symm

private lemma base_disjoint_carrier (n : ℕ) (k : Fin 3) : Disjoint base (carrier n k) := by
  have hs : base ⊆ triangle (stage n) 0 (envelope n) :=
    (show base ⊆ triangle (stage 0) 0 (envelope 0) from sdiff_subset).trans
      (envelope_triangle_mono (Nat.zero_le n))
  rw [carrier_foot]
  exact (triangle_disjoint_foot _ _ _ _ _).mono_left hs

private lemma piece_pairwise :
    Pairwise (fun p q : ℕ × Fin 3 => Disjoint (piece p.1 p.2) (piece q.1 q.2)) :=
  fun _ _ h => (carrier_pairwise h).mono (piece_subset _ _) (piece_subset _ _)

private lemma layer_pairwise : Pairwise (fun i j : ℕ => Disjoint (layer i) (layer j)) := by
  intro i j hij
  simp only [layer, disjoint_iUnion_left, disjoint_iUnion_right]
  intro k l
  exact piece_pairwise (i := (i,l)) (j := (j,k)) (by intro h; exact hij (congrArg Prod.fst h))

private lemma base_disjoint_layer (n : ℕ) : Disjoint base (layer n) := by
  exact disjoint_iUnion_right.mpr (fun k => (base_disjoint_carrier n k).mono_right (piece_subset
    n k))

private lemma piece_section_le (n : ℕ) (k : Fin 3) (m t : ℝ) :
    sectionMeasure (piece n k) m t ≤ ENNReal.ofReal (4 * radius n) :=
  (measure_mono (show sectionSet (piece n k) m t ⊆ sectionSet (carrier n k) m t
    from fun _ h => piece_subset n k h)).trans (triangle_section_le _ _ (radius_pos n).le m t)

private lemma piece_section_finite (n : ℕ) (k : Fin 3) (m t : ℝ) :
    sectionMeasure (piece n k) m t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (piece_section_le n k m t)

private lemma layer_section_le (n : ℕ) (m t : ℝ) :
    sectionMeasure (layer n) m t ≤ ENNReal.ofReal (12 * radius n) := by
  have hr := (radius_pos n).le
  unfold sectionMeasure layer
  rw [sectionSet_iUnion]
  calc
    _ ≤ ∑ k : Fin 3, volume (sectionSet (piece n k) m t) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin 3, ENNReal.ofReal (4 * radius n) := Finset.sum_le_sum fun k _ =>
      piece_section_le n k m t
    _ = _ := by
      simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private lemma layer_section_finite (n : ℕ) (m t : ℝ) : sectionMeasure (layer n) m t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (layer_section_le n m t)

private lemma layer_formula (n : ℕ) (m t : ℝ) :
    sectionValue (layer n) m t = ∑ k : Fin 3, sectionValue (piece n k) m t := by
  apply sectionValue_iUnion (measurable_piece n) _ (fun k => piece_section_finite n k m t)
  intro k l h
  exact piece_pairwise (i := (n,k)) (j := (n,l)) (by intro he; exact h (congrArg Prod.snd he))

private lemma candidate_section_bound (m t : ℝ) :
    sectionMeasure candidate m t ≤ ENNReal.ofReal 28 := by
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (12 * (1 / 2 : ℝ) ^ n) = ENNReal.ofReal 24 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_two.mul_left 12), tsum_mul_left, tsum_geometric_two]
    norm_num
  unfold sectionMeasure candidate
  rw [sectionSet_union, sectionSet_iUnion]
  calc
    _ ≤ volume (sectionSet base m t) + volume (⋃ n, sectionSet (layer n) m t) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal 4 + ∑' n, sectionMeasure (layer n) m t := add_le_add
      (by simpa only [base, sectionMeasure, mul_one] using
        cell_section_le true 0 (by norm_num : (0 : ℝ) ≤ 1) m t)
      (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal 4 + ∑' n : ℕ, ENNReal.ofReal (12 * (1 / 2 : ℝ) ^ n) := by
      gcongr with n
      exact (layer_section_le n m t).trans (ENNReal.ofReal_le_ofReal (by linarith [radius_le n]))
    _ = _ := by rw [hgeom]; norm_num

private lemma candidate_section_finite (m t : ℝ) : sectionMeasure candidate m t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (candidate_section_bound m t)

private lemma candidate_formula (m t : ℝ) :
    sectionValue candidate m t = sectionValue base m t + ∑' n, sectionValue (layer n) m t := by
  have hf : sectionMeasure (⋃ n, layer n) m t ≠ ∞ :=
    measure_ne_top_of_subset (show sectionSet (⋃ n, layer n) m t ⊆ sectionSet candidate m t
      from fun _ h => Or.inr h) (candidate_section_finite m t)
  rw [candidate, sectionValue_union (MeasurableSet.iUnion measurable_layer)
    (disjoint_iUnion_right.mpr base_disjoint_layer) (cell_section_finite _ _ (by norm_num) _ _) hf]
  congr 1
  unfold sectionValue sectionMeasure
  rw [sectionSet_iUnion, measure_iUnion
    (show Pairwise (fun i j => Disjoint (sectionSet (layer i) m t) (sectionSet (layer j) m t))
      from fun i j hij => (layer_pairwise hij).preimage _)
    (fun n => measurable_section (measurable_layer n) m t)]
  exact ENNReal.tsum_toReal_eq (fun n => layer_section_finite n m t)

private lemma candidate_series (m t : ℝ) : Summable (fun n => sectionValue (layer n) m t) := by
  apply Summable.of_nonneg_of_le (fun _ => sectionValue_nonneg _ _ _)
    (f := fun n => 12 * (1 / 2 : ℝ) ^ n)
  · intro n
    have hr := (radius_pos n).le
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (layer_section_le n m t)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans (by linarith [radius_le n])
  · exact summable_geometric_two.mul_left 12

private def partialValue (N : ℕ) (m t : ℝ) : ℝ :=
  sectionValue base m t + ∑ n ∈ Finset.range N, sectionValue (layer n) m t

private lemma partialValue_limit (m t : ℝ) :
    Tendsto (fun N => partialValue N m t) atTop (𝓝 (sectionValue candidate m t)) := by
  rw [candidate_formula]
  exact tendsto_const_nhds.add (candidate_series m t).hasSum.tendsto_sum_nat

private def proj (m : ℝ) (p : Plane) : ℝ := p.1 - m * p.2

private def projVertex (m : ℝ) (k : Fin 3) : ℝ := proj m (vertex k)

private def projectedCenter (m : ℝ) (n : ℕ) (k : Fin 3) : ℝ := proj m (center n k)

private def projectionWindow (m : ℝ) (n : ℕ) (k : Fin 3) : Set ℝ :=
  {t | |t - projectedCenter m n k| ≤ 2 * (1 + |m|) * radius n}

private lemma proj_center (m : ℝ) (n : ℕ) (k : Fin 3) :
    projectedCenter m n k = orient (stage n) * centerSize n * projVertex m k := by
  dsimp [projectedCenter, proj, center, projVertex]
  ring

private lemma proj_mem {e : Bool} {c p : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hp : p ∈ triangle e c r) (m : ℝ) : |proj m p - proj m c| ≤ 2 * (1 + |m|) * r := by
  have h0 := triangle_coord_abs hr hp 0
  have h1 := triangle_coord_abs hr hp 1
  simp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  calc
    |proj m p - proj m c| = |(p.1 - c.1) - m * (p.2 - c.2)| := by congr 1; dsimp [proj]; ring
    _ ≤ |p.1 - c.1| + |m * (p.2 - c.2)| := abs_sub _ _
    _ = |p.1 - c.1| + |m| * |p.2 - c.2| := by rw [abs_mul]
    _ ≤ 2 * r + |m| * (2 * r) := add_le_add h0 (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = _ := by ring

private lemma piece_section_zero {n : ℕ} {k : Fin 3} {m t : ℝ} (ht : t ∉ projectionWindow m n k) :
    sectionValue (piece n k) m t = 0 := by
  have hs : sectionSet (piece n k) m t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have h := proj_mem (radius_pos n).le (piece_subset n k hs) m
    apply ht
    change |t - projectedCenter m n k| ≤ _
    simpa only [projectedCenter, proj, show t + m * s - m * s = t by ring] using h
  simp only [sectionValue, sectionMeasure, hs, measure_empty, ENNReal.toReal_zero]

private lemma piece_flat {n : ℕ} {k : Fin 3} {m x : ℝ} (hx : x ∉ projectionWindow m n k) :
    ∀ᶠ y in 𝓝 x, sectionValue (piece n k) m y = sectionValue (piece n k) m x := by
  have hopen : IsOpen (projectionWindow m n k)ᶜ :=
    (isClosed_le (by fun_prop) continuous_const).isOpen_compl
  have hev : ∀ᶠ y in 𝓝 x, y ∉ projectionWindow m n k := hopen.mem_nhds hx
  exact hev.mono (fun y hy => by rw [piece_section_zero hy, piece_section_zero hx])

private lemma projectedCenter_gap (m : ℝ) (k : Fin 3) {i j : ℕ} (_hij : i < j) :
    |projVertex m k| * (centerSize j - centerSize i) ≤
      |projectedCenter m j k - projectedCenter m i k| := by
  rw [proj_center, proj_center]
  have h : |orient (stage j) * centerSize j - orient (stage i) * centerSize i| ≥
      centerSize j - centerSize i := by
    cases stage j <;> cases stage i <;> simp only [orient,
      ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    · rw [show -centerSize j - -centerSize i = -(centerSize j - centerSize i) by ring, abs_neg]
      exact le_abs_self _
    · rw [show -centerSize j - centerSize i = -(centerSize j + centerSize i) by ring, abs_neg]
      exact (by linarith [centerSize_pos i] : centerSize j - centerSize i ≤ centerSize j +
        centerSize i).trans
        (le_abs_self _)
    · exact (by linarith [centerSize_pos i] : centerSize j - centerSize i ≤ centerSize j +
      centerSize i).trans
        (by simpa only [sub_neg_eq_add] using le_abs_self (centerSize j + centerSize i))
    · exact le_abs_self _
  rw [← sub_mul, abs_mul]
  nlinarith [abs_nonneg (projVertex m k)]

private lemma window_separation (m : ℝ) (k : Fin 3) (hk : projVertex m k ≠ 0) :
    ∃ N : ℕ, ∀ {i j : ℕ}, N ≤ i → N ≤ j → i ≠ j →
      Disjoint (projectionWindow m i k) (projectionWindow m j k) := by
  have hkpos := abs_pos.mpr hk
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * (1 + |m|) / |projVertex m k|)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, ?_⟩
  have oneWay {i j : ℕ} (hi : N ≤ i) (hij : i < j) :
      Disjoint (projectionWindow m i k) (projectionWindow m j k) := by
    apply Set.disjoint_left.mpr
    intro t hti htj
    have hti' : |t - projectedCenter m i k| ≤ 2 * (1 + |m|) :=
      hti.trans (by nlinarith [radius_le_one i, abs_nonneg m])
    have htj' : |t - projectedCenter m j k| ≤ 2 * (1 + |m|) :=
      htj.trans (by nlinarith [radius_le_one j, abs_nonneg m])
    have hdist : |projectedCenter m j k - projectedCenter m i k| ≤ 4 * (1 + |m|) := by
      have h := abs_sub_le (projectedCenter m j k) t (projectedCenter m i k)
      rw [abs_sub_comm (projectedCenter m j k) t] at h
      linarith
    have hg := projectedCenter_gap m k hij
    have hp : (2 : ℝ) ^ N ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
    have hc := centerSize_gap hij
    have hN' := (div_lt_iff₀ hkpos).mp hN
    nlinarith
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact oneWay hi h
  · exact (oneWay hj h).symm

private lemma window_card {m : ℝ} {k : Fin 3} {N : ℕ}
    (hsep : ∀ {i j : ℕ}, N ≤ i → N ≤ j → i ≠ j →
      Disjoint (projectionWindow m i k) (projectionWindow m j k))
    (s : Finset ℕ) (t : ℝ) : (s.filter (fun n => t ∈ projectionWindow m n k)).card ≤ N + 1 := by
  classical
  let a := s.filter (fun n => t ∈ projectionWindow m n k)
  have hearly : (a.filter (fun n => n < N)).card ≤ N := by
    calc
      _ ≤ (Finset.range N).card := Finset.card_le_card (by
        intro n hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
      _ = N := Finset.card_range N
  have hlate : (a.filter (fun n => ¬n < N)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hti : t ∈ projectionWindow m i k := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have htj : t ∈ projectionWindow m j k := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    exact (Set.disjoint_left.mp (hsep (Nat.le_of_not_gt (Finset.mem_filter.mp hi).2)
      (Nat.le_of_not_gt (Finset.mem_filter.mp hj).2) hij)) hti htj
  have heq := Finset.card_filter_add_card_filter_not (s := a) (fun n => n < N)
  change a.card ≤ N + 1
  omega

private lemma pieces_lip {m K : ℝ} (hK : 0 ≤ K)
    (htri : ∀ (e : Bool) (c : Plane) (r : ℝ), LipBound K (sectionValue (triangle e c r) m))
    (n : ℕ) (k : Fin 3) : LipBound (5 * K) (sectionValue (piece n k) m) := by
  unfold piece
  split
  · exact (htri _ _ _).mono (by linarith)
  · exact cell_generic_lip htri _ _ (radius_pos n)

private lemma ray_generic_lip {m K : ℝ} (hK : 0 ≤ K)
    (htri : ∀ (e : Bool) (c : Plane) (r : ℝ), LipBound K (sectionValue (triangle e c r) m))
    (k : Fin 3) (hk : projVertex m k ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : Finset ℕ,
      LipBound L (fun t => ∑ n ∈ s, sectionValue (piece n k) m t) := by
  obtain ⟨N, hN⟩ := window_separation m k hk
  refine ⟨((N + 1 : ℕ) : ℝ) * (5 * K), by positivity, ?_⟩
  intro s
  exact finite_lip_of_active s (by positivity) (fun n _ => pieces_lip hK htri n k)
    (fun n => projectionWindow m n k) (N + 1) (window_card hN s)
    (fun n _ x hx => piece_flat hx)

private lemma generic_candidate_lip {m : ℝ} (hm : m ≠ 0) (hm1 : m + 1 ≠ 0)
    (hv : ∀ k : Fin 3, projVertex m k ≠ 0) :
    ∃ K : ℝ, LipBound K (sectionValue candidate m) := by
  obtain ⟨K, hK, htri⟩ := triangle_generic_lip hm hm1
  obtain ⟨L0, hL0, h0⟩ := ray_generic_lip hK htri 0 (hv 0)
  obtain ⟨L1, hL1, h1⟩ := ray_generic_lip hK htri 1 (hv 1)
  obtain ⟨L2, hL2, h2⟩ := ray_generic_lip hK htri 2 (hv 2)
  refine ⟨5 * K + (L0 + L1 + L2), lip_limit (f := fun N => partialValue N m) ?_
    (partialValue_limit m)⟩
  intro N
  have hb : LipBound (5 * K) (sectionValue base m) := cell_generic_lip htri true 0 (by norm_num)
  have h := hb.add (((h0 (Finset.range N)).add (h1 (Finset.range N))).add (h2 (Finset.range N)))
  convert h using 1
  ext t
  simp only [partialValue, layer_formula, Fin.sum_univ_succ, Finset.univ_unique,
    Finset.sum_singleton, Finset.sum_add_distrib]
  change sectionValue base m t +
    (∑ n ∈ Finset.range N, sectionValue (piece n 0) m t +
    (∑ n ∈ Finset.range N, sectionValue (piece n 1) m t +
    ∑ n ∈ Finset.range N, sectionValue (piece n 2) m t)) = _
  ring

private def cycle : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by intro k; fin_cases k <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

private lemma rotate_add (p q : Plane) : rotate (p + q) = rotate p + rotate q := by
  ext <;> simp [rotate]
  ring

private lemma rotate_smul (a : ℝ) (p : Plane) : rotate (a • p) = a • rotate p := by
  ext <;> simp [rotate]
  ring

private lemma rotate_zero : rotate (0 : Plane) = 0 := by ext <;> simp [rotate]

private lemma rotate_vertex (k : Fin 3) : rotate (vertex k) = vertex (cycle k) := by
  fin_cases k <;> norm_num [cycle, vertex, rotate]

private lemma rotate_footCenter (e : Bool) (c : Plane) (a r : ℝ) (k : Fin 3) :
    rotate (footCenter e c a r k) = footCenter e (rotate c) a r (cycle k) := by
  simp only [footCenter, rotate_add, rotate_smul, rotate_vertex]

private lemma foot_rotate (e : Bool) (c p : Plane) (a r : ℝ) (k : Fin 3) :
    p ∈ foot e c a r k ↔ rotate p ∈ foot e (rotate c) a r (cycle k) := by
  unfold foot
  rw [triangle_rotate e.not, rotate_footCenter]

private lemma feet_rotate (e : Bool) (c p : Plane) (a r : ℝ) :
    p ∈ (⋃ k : Fin 3, foot e c a r k) ↔
      rotate p ∈ (⋃ k : Fin 3, foot e (rotate c) a r k) := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨cycle k, (foot_rotate e c p a r k).mp hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨l, rfl⟩ := cycle.surjective k
    exact ⟨l, (foot_rotate e c p a r l).mpr hk⟩

private lemma cell_rotate (e : Bool) (c p : Plane) (r : ℝ) :
    p ∈ cell e c r ↔ rotate p ∈ cell e (rotate c) r := by
  simp only [cell, Set.mem_sdiff, mem_union]
  rw [triangle_rotate e c p r, triangle_rotate (!e) c p (2 * r / 7),
    feet_rotate (!e) c p (2 * r / 7) (r / 7)]

private lemma center_rotate (n : ℕ) (k : Fin 3) : rotate (center n k) = center n (cycle k) := by
  simp only [center, rotate_smul, rotate_vertex]

private lemma piece_rotate (n : ℕ) (k : Fin 3) (p : Plane) :
    p ∈ piece n k ↔ rotate p ∈ piece n (cycle k) := by
  unfold piece
  split
  · unfold carrier
    rw [triangle_rotate, center_rotate]
  · rw [cell_rotate, center_rotate]

private lemma layer_rotate (n : ℕ) (p : Plane) : p ∈ layer n ↔ rotate p ∈ layer n := by
  simp only [layer, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨cycle k, (piece_rotate n k p).mp hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨l, rfl⟩ := cycle.surjective k
    exact ⟨l, (piece_rotate n l p).mpr hk⟩

private lemma candidate_rotate (p : Plane) : p ∈ candidate ↔ rotate p ∈ candidate := by
  simp only [candidate, mem_union, mem_iUnion, base]
  rw [cell_rotate true 0 p 1, rotate_zero]
  exact or_congr Iff.rfl (exists_congr (fun n => layer_rotate n p))

private lemma candidate_unrotate (p : Plane) : p ∈ candidate ↔ unrotate p ∈ candidate := by
  have h := candidate_rotate (unrotate p)
  simpa only [rotate_unrotate] using h.symm

private lemma cell_axis_translate (e : Bool) (c : Plane) (r t : ℝ) (hr : 0 < r) :
    sectionValue (cell e c r) 1 t = sectionValue (cell e 0 r) 1 (t - (c.1 - c.2)) := by
  rw [cell_formula e c hr, cell_formula e 0 hr]
  simp only [triangle_axis, foot, footCenter, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, zero_add,
    sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

private def axisBlock (r t : ℝ) : ℝ := sectionValue (cell true 0 r) 1 t + tent (3 * r / 7) t

private lemma axisBlock_formula {r : ℝ} (hr : 0 < r) (t : ℝ) :
    axisBlock r t = tent r t - tent (2 * r / 7) t -
      (tent (r / 7) (t - 9 * r / 7) + tent (r / 7) (t + 9 * r / 7) + tent (r / 7) t) +
      tent (3 * r / 7) t := by
  rw [axisBlock, cell_formula true 0 hr]
  simp only [triangle_axis, foot, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    footCenter, orient, vertex, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    zero_add, Prod.fst_zero, Prod.snd_zero, Prod.smul_mk,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  have h0 : (-(2 * r / 7 + r / 7)) * -2 - (-(2 * r / 7 + r / 7)) * 1 = 9 * r / 7 := by ring
  have h1 : (-(2 * r / 7 + r / 7)) * 1 - (-(2 * r / 7 + r / 7)) * -2 = -(9 * r / 7) := by ring
  simp only [neg_one_mul, h0, h1, sub_self, sub_zero, sub_neg_eq_add]
  ring

private lemma axisBlock_lip {r : ℝ} (hr : 0 < r) : LipBound 3 (axisBlock r) := by
  have ht (e : Bool) (c : Plane) (a : ℝ) : LipBound (1 / 2) (sectionValue (triangle e c a) 1) := by
    intro x y
    simpa only [triangle_axis, show (x - (c.1 - c.2)) - (y - (c.1 - c.2)) = x - y by ring] using
      lip_tent a (x - (c.1 - c.2)) (y - (c.1 - c.2))
  have h := (cell_generic_lip ht true 0 hr).add (lip_tent (3 * r / 7))
  change LipBound 3 (fun t => sectionValue (cell true 0 r) 1 t + tent (3 * r / 7) t)
  convert h using 1
  norm_num

private lemma tent_zero_of_large {r t : ℝ} (ht : 3 * r ≤ |t|) : tent r t = 0 := by
  simp [tent, max_eq_right (by linarith : 3 * r - |t| ≤ 0)]

private lemma tent_small {r t : ℝ} (ht : |t| ≤ 3 * r) : tent r t = (3 * r - |t|) / 2 := by
  rw [tent, max_eq_left (by linarith : 0 ≤ 3 * r - |t|)]

private lemma axisBlock_flat {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 3 * r / 7) :
    axisBlock r t = 3 * r / 2 := by
  rw [axisBlock_formula hr]
  have hneg : 3 * (r / 7) ≤ |t - 9 * r / 7| := by
    have h := (abs_le.mp ht).2
    have ha := neg_abs_le (t - 9 * r / 7)
    linarith
  have hpos : 3 * (r / 7) ≤ |t + 9 * r / 7| := by
    have h := (abs_le.mp ht).1
    have ha := le_abs_self (t + 9 * r / 7)
    linarith
  rw [tent_zero_of_large hneg, tent_zero_of_large hpos,
    tent_small (by linarith : |t| ≤ 3 * r),
    tent_small (by linarith : |t| ≤ 3 * (2 * r / 7)),
    tent_small (by linarith : |t| ≤ 3 * (r / 7)),
    tent_small (by linarith : |t| ≤ 3 * (3 * r / 7))]
  ring

private lemma axisBlock_zero {r t : ℝ} (hr : 0 < r) (ht : 3 * r ≤ |t|) : axisBlock r t = 0 := by
  rw [axisBlock_formula hr]
  have hminus : 3 * (r / 7) ≤ |t - 9 * r / 7| := by
    have h := abs_sub_le t (9 * r / 7) 0
    simp only [sub_zero, abs_of_pos (by positivity : 0 < 9 * r / 7)] at h
    linarith
  have hplus : 3 * (r / 7) ≤ |t + 9 * r / 7| := by
    have h := abs_sub_le t (-(9 * r / 7)) 0
    simp only [sub_zero, sub_neg_eq_add, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 9 * r / 7)]
      at h
    linarith
  rw [tent_zero_of_large ht, tent_zero_of_large (by linarith : 3 * (2 * r / 7) ≤ |t|),
    tent_zero_of_large hminus, tent_zero_of_large hplus,
    tent_zero_of_large (by linarith : 3 * (r / 7) ≤ |t|),
    tent_zero_of_large (by linarith : 3 * (3 * r / 7) ≤ |t|)]
  ring

private def axisWindow (j : ℕ) : Set ℝ :=
  {t | 3 * (1 / 4 : ℝ) ^ j / 7 ≤ |t| ∧ |t| ≤ 3 * (1 / 4 : ℝ) ^ j}

private lemma axisWindow_two_apart {i j : ℕ} (hij : i + 2 ≤ j) :
    Disjoint (axisWindow i) (axisWindow j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  have hp : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ (i + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  rw [pow_add] at hp
  norm_num at hp
  have hpos := pow_pos (by norm_num : (0 : ℝ) < 1 / 4) i
  have h1 : 3 * (1 / 4 : ℝ) ^ i / 7 ≤ |t| := hi.1
  have h2 : |t| ≤ 3 * (1 / 4 : ℝ) ^ j := hj.2
  nlinarith

private lemma axisWindow_card (s : Finset ℕ) (t : ℝ) :
    (s.filter (fun i => t ∈ axisWindow i)).card ≤ 2 := by
  classical
  let a := s.filter (fun i => t ∈ axisWindow i)
  change a.card ≤ 2
  by_cases ha : a.Nonempty
  · let i := a.min' ha
    have hi : i ∈ a := Finset.min'_mem a ha
    have hs : a ⊆ {i, i + 1} := by
      intro j hj
      have hle : i ≤ j := Finset.min'_le a j hj
      have hlt : j < i + 2 := by
        by_contra h
        exact (Set.disjoint_left.mp (axisWindow_two_apart (Nat.le_of_not_gt h)))
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hs).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

private lemma axisBlock_locally_flat (i : ℕ) (t : ℝ) (ht : t ∉ axisWindow i) :
    ∀ᶠ y in 𝓝 t, axisBlock ((1 / 4 : ℝ) ^ i) y = axisBlock ((1 / 4 : ℝ) ^ i) t := by
  have hr := pow_pos (by norm_num : (0 : ℝ) < 1 / 4) i
  change ¬ (3 * (1 / 4 : ℝ) ^ i / 7 ≤ |t| ∧ |t| ≤ 3 * (1 / 4 : ℝ) ^ i) at ht
  by_cases h : |t| < 3 * (1 / 4 : ℝ) ^ i / 7
  · have hev : ∀ᶠ y in 𝓝 t, |y| < 3 * (1 / 4 : ℝ) ^ i / 7 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds h
    exact hev.mono (fun y hy => by rw [axisBlock_flat hr hy.le, axisBlock_flat hr h.le])
  · have h' : 3 * (1 / 4 : ℝ) ^ i < |t| := lt_of_not_ge (fun h' => ht ⟨le_of_not_gt h, h'⟩)
    have hev : ∀ᶠ y in 𝓝 t, 3 * (1 / 4 : ℝ) ^ i < |y| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds h'
    exact hev.mono (fun y hy => by rw [axisBlock_zero hr hy.le, axisBlock_zero hr h'.le])

private lemma axisBlocks_lip (s : Finset ℕ) :
    LipBound 6 (fun t => ∑ j ∈ s, axisBlock ((1 / 4 : ℝ) ^ j) t) := by
  have h := finite_lip_of_active s (by norm_num : (0 : ℝ) ≤ 3)
    (fun i _ => axisBlock_lip (pow_pos (by norm_num) i)) axisWindow 2
    (axisWindow_card s) (fun i _ t ht => axisBlock_locally_flat i t ht)
  norm_num at h
  exact h

private lemma axis_pair_formula (M : ℕ) (t : ℝ) :
    sectionValue base 1 t + ∑ n ∈ Finset.range (2 * M + 1), sectionValue (piece n 2) 1 t =
      ∑ j ∈ Finset.range (M + 1), axisBlock ((1 / 4 : ℝ) ^ j) t := by
  have hc (n : ℕ) : (center n 2).1 - (center n 2).2 = 0 := by simp [center, vertex]
  have heven (j : ℕ) : sectionValue (piece (2 * j) 2) 1 t = tent (3 / 7 * (1 / 4 : ℝ) ^ j) t := by
    rw [piece, (stage_pair j).1, ite_eq_left rfl]
    rw [carrier, triangle_axis, hc, sub_zero, (radius_pair j).1]
  have hodd (j : ℕ) : sectionValue (piece (2 * j + 1) 2) 1 t =
      sectionValue (cell true 0 ((1 / 4 : ℝ) ^ (j + 1))) 1 t := by
    rw [piece, (stage_pair j).2, ite_eq_right Bool.false_ne_true]
    rw [cell_axis_translate _ _ _ _ (radius_pos _), hc, sub_zero, (radius_pair j).2]
    rfl
  induction M with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, pow_zero]
    rw [show 0 = 2 * 0 by rfl, heven 0]
    simp [axisBlock, base]
  | succ M ih =>
    have hn : 2 * (M + 1) + 1 = ((2 * M + 1) + 1) + 1 := by omega
    rw [hn, Finset.sum_range_succ (n := (2 * M + 1) + 1),
      Finset.sum_range_succ (n := 2 * M + 1),
      show 2 * M + 1 + 1 = 2 * (M + 1) by omega, heven (M + 1), hodd M]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← add_assoc, ← add_assoc, ih]
    rw [axisBlock]
    rw [show 3 / 7 * (1 / 4 : ℝ) ^ (M + 1) = 3 * (1 / 4 : ℝ) ^ (M + 1) / 7 by ring]
    ring

private lemma axis_candidate_lip : ∃ K : ℝ, LipBound K (sectionValue candidate 1) := by
  obtain ⟨K, hK, htri⟩ := triangle_generic_lip (m := 1) (by norm_num) (by norm_num)
  obtain ⟨L0, hL0, h0⟩ := ray_generic_lip hK htri 0 (by norm_num [projVertex, proj, vertex])
  obtain ⟨L1, hL1, h1⟩ := ray_generic_lip hK htri 1 (by norm_num [projVertex, proj, vertex])
  refine ⟨6 + (L0 + L1), lip_limit (f := fun N => partialValue (2 * N + 1) 1) ?_ ?_⟩
  · intro N
    have h := (axisBlocks_lip (Finset.range (N + 1))).add
      ((h0 (Finset.range (2 * N + 1))).add (h1 (Finset.range (2 * N + 1))))
    convert h using 1
    ext t
    rw [← axis_pair_formula N t]
    simp only [partialValue, layer_formula, Fin.sum_univ_succ, Finset.univ_unique,
      Finset.sum_singleton, Finset.sum_add_distrib]
    change sectionValue base 1 t +
      (∑ n ∈ Finset.range (2 * N + 1), sectionValue (piece n 0) 1 t +
      (∑ n ∈ Finset.range (2 * N + 1), sectionValue (piece n 1) 1 t +
      ∑ n ∈ Finset.range (2 * N + 1), sectionValue (piece n 2) 1 t)) = _
    ring
  · intro t
    exact (partialValue_limit 1 t).comp (tendsto_atTop_mono
      (fun N => by omega : ∀ N : ℕ, N ≤ 2 * N + 1) tendsto_id)

private def step (x : ℝ) : ℝ := if x < 0 then 0 else 1

private def regularTriangle (e : Bool) (c : Plane) (r t : ℝ) : ℝ :=
  if e then max (t - c.1 + 2 * r) 0 - max (t - c.1 - r) 0
  else -max (t - c.1 + r) 0 + max (t - c.1 - 2 * r) 0

private def edge (e : Bool) (c : Plane) (r : ℝ) : ℝ := c.1 + orient e * r

private def regularCell (e : Bool) (c : Plane) (r t : ℝ) : ℝ :=
  regularTriangle e c r t - regularTriangle (!e) c (2 * r / 7) t -
    ∑ k : Fin 3, regularTriangle e (footCenter (!e) c (2 * r / 7) (r / 7) k) (r / 7) t

private lemma triangle_vertical (e : Bool) (c : Plane) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sectionValue (triangle e c r) 0 t = regularTriangle e c r t -
      (3 * orient e * r) * step (t - edge e c r) := by
  cases e
  · by_cases h : t - c.1 < -r
    · have hs : sectionSet (triangle false c r) 0 t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro s hs
        have h0 := hs 0
        norm_num [triangle, sectionSet, coord] at h0
        linarith
      simp only [sectionValue, sectionMeasure, hs, measure_empty, ENNReal.toReal_zero,
        regularTriangle, Bool.false_eq_true, ite_false, edge, orient, step,
        neg_one_mul]
      rw [ite_eq_left (by linarith : t - (c.1 + -r) < 0),
        max_eq_right (by linarith : t - c.1 + r ≤ 0),
        max_eq_right (by linarith : t - c.1 - 2 * r ≤ 0)]
      ring
    · have hs : sectionSet (triangle false c r) 0 t = Icc (c.2 - r) (c.1 + c.2 + r - t) := by
        ext s
        simp only [sectionSet, triangle, Bool.false_eq_true, ↓reduceIte, coord, neg_sub,
          tsub_le_iff_right, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Matrix.cons_val_fin_one, forall_const, zero_mul, add_zero,
          mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h0, h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith, by linarith⟩
      change volume.real (sectionSet (triangle false c r) 0 t) = _
      rw [hs, Real.volume_real_Icc]
      simp only [regularTriangle, Bool.false_eq_true, ite_false, edge, orient, step, neg_one_mul]
      rw [ite_eq_right (by linarith : ¬t - (c.1 + -r) < 0),
        max_eq_left (by linarith : 0 ≤ t - c.1 + r)]
      by_cases h2 : t - c.1 ≤ 2 * r
      · rw [max_eq_right (by linarith : t - c.1 - 2 * r ≤ 0),
          max_eq_left (by linarith : 0 ≤ c.1 + c.2 + r - t - (c.2 - r))]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ t - c.1 - 2 * r),
          max_eq_right (by linarith : c.1 + c.2 + r - t - (c.2 - r) ≤ 0)]
        ring
  · by_cases h : t - c.1 < r
    · have hs : sectionSet (triangle true c r) 0 t = Ioo (c.1 + c.2 - r - t) (c.2 + r) := by
        ext s
        simp only [sectionSet, triangle, ↓reduceIte, coord, Fin.forall_fin_succ,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
          forall_const, zero_mul, add_zero, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨h0, h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith, by linarith⟩
      change volume.real (sectionSet (triangle true c r) 0 t) = _
      rw [hs, Real.volume_real_Ioo]
      simp only [regularTriangle, ite_true, edge, orient, step, one_mul]
      rw [ite_eq_left (by linarith : t - (c.1 + r) < 0),
        max_eq_right (by linarith : t - c.1 - r ≤ 0)]
      have heq : c.2 + r - (c.1 + c.2 - r - t) = t - c.1 + 2 * r := by ring
      rw [heq]
      ring
    · have hs : sectionSet (triangle true c r) 0 t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro s hs
        have h0 := hs 0
        norm_num [triangle, sectionSet, coord] at h0
        linarith
      simp only [sectionValue, sectionMeasure, hs, measure_empty, ENNReal.toReal_zero,
        regularTriangle, ite_true, edge, orient, step, one_mul]
      rw [ite_eq_right (by linarith : ¬t - (c.1 + r) < 0),
        max_eq_left (by linarith : 0 ≤ t - c.1 + 2 * r),
        max_eq_left (by linarith : 0 ≤ t - c.1 - r)]
      ring

private lemma regularTriangle_lip (e : Bool) (c : Plane) (r : ℝ) :
    LipBound 2 (regularTriangle e c r) := by
  have hp (a : ℝ) : LipBound 1 (fun t => max (t + a) 0) := by
    have h := lip_positivePart (lip_affine 1 a)
    simpa only [abs_one, one_mul] using h
  cases e
  · have h := (hp (-c.1 - 2 * r)).sub (hp (-c.1 + r))
    convert h using 1
    · norm_num
    · ext t
      dsimp [regularTriangle]
      rw [show t + (-c.1 - 2 * r) = t - c.1 - 2 * r by ring,
        show t + (-c.1 + r) = t - c.1 + r by ring]
      ring
  · have h := (hp (-c.1 + 2 * r)).sub (hp (-c.1 - r))
    convert h using 1
    · norm_num
    · ext t
      dsimp [regularTriangle]
      rw [show t + (-c.1 + 2 * r) = t - c.1 + 2 * r by ring,
        show t + (-c.1 - r) = t - c.1 - r by ring]

private lemma regularCell_lip (e : Bool) (c : Plane) (r : ℝ) : LipBound 10 (regularCell e c r) := by
  have h := ((regularTriangle_lip e c r).sub (regularTriangle_lip (!e) c (2 * r / 7))).sub
    (LipBound.sum (Finset.univ : Finset (Fin 3)) (fun k _ =>
      regularTriangle_lip e (footCenter (!e) c (2 * r / 7) (r / 7) k) (r / 7)))
  change LipBound 10 (fun t => regularTriangle e c r t - regularTriangle (!e) c (2 * r / 7) t -
    ∑ k : Fin 3, regularTriangle e (footCenter (!e) c (2 * r / 7) (r / 7) k) (r / 7) t)
  convert h using 1
  norm_num

private lemma edge_foot0 (e : Bool) (c : Plane) (r : ℝ) :
    edge e (footCenter (!e) c (2 * r / 7) (r / 7) 0) (r / 7) = edge e c r := by
  simp [edge, footCenter, vertex, orient_not]
  ring

private lemma edge_foot1 (e : Bool) (c : Plane) (r : ℝ) :
    edge e (footCenter (!e) c (2 * r / 7) (r / 7) 1) (r / 7) = edge (!e) c (2 * r / 7) := by
  simp [edge, footCenter, vertex, orient_not]
  ring

private lemma edge_foot2 (e : Bool) (c : Plane) (r : ℝ) :
    edge e (footCenter (!e) c (2 * r / 7) (r / 7) 2) (r / 7) = edge (!e) c (2 * r / 7) := by
  simp [edge, footCenter, vertex, orient_not]
  ring

private lemma cell_vertical (e : Bool) (c : Plane) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sectionValue (cell e c r) 0 t = regularCell e c r t -
      (18 / 7 * orient e * r) * step (t - edge e c r) := by
  rw [cell_formula e c hr]
  simp only [foot, Bool.not_not, triangle_vertical e c hr,
    triangle_vertical (!e) c (by positivity : 0 < 2 * r / 7)]
  have ht (k : Fin 3) := triangle_vertical e (footCenter (!e) c (2 * r / 7) (r / 7) k)
    (by positivity : 0 < r / 7) t
  simp_rw [ht]
  unfold regularCell
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    edge_foot0, orient_not]
  change _ = regularTriangle e c r t - regularTriangle (!e) c (2 * r / 7) t -
    (regularTriangle e (footCenter (!e) c (2 * r / 7) (r / 7) 0) (r / 7) t +
    (regularTriangle e (footCenter (!e) c (2 * r / 7) (r / 7) 1) (r / 7) t +
    regularTriangle e (footCenter (!e) c (2 * r / 7) (r / 7) 2) (r / 7) t)) - _
  simp only [Fin.default_eq_zero]
  rw [show (Fin.succ 0 : Fin 3) = 1 by rfl,
    show (Fin.succ (Fin.succ (0 : Fin 1)) : Fin 3) = 2 by rfl]
  rw [edge_foot1, edge_foot2]
  ring

private def regularPiece (n : ℕ) (k : Fin 3) (t : ℝ) : ℝ :=
  if stage n then regularTriangle (!(stage n)) (center n k) (radius n) t
  else regularCell (!(stage n)) (center n k) (radius n) t

private def jumpSize (n : ℕ) : ℝ := -orient (stage n) * (9 / 7) * (1 / 2) ^ n

private def envelopeEdge (n : ℕ) : ℝ := orient (stage n) * envelope n

private lemma jumpSize_succ (n : ℕ) : jumpSize (n + 1) = -jumpSize n / 2 := by
  simp only [jumpSize, stage, orient_not, neg_neg, pow_succ]
  ring

private lemma edge_carrier0 (n : ℕ) :
    edge (!(stage n)) (center n 0) (radius n) = envelopeEdge (n + 1) := by
  simp [edge, center, vertex, orient_not, envelopeEdge, envelope, stage, centerSize]
  ring

private lemma edge_carrier1 (n : ℕ) :
    edge (!(stage n)) (center n 1) (radius n) = envelopeEdge n := by
  simp [edge, center, vertex, orient_not, envelopeEdge, centerSize]
  ring

private lemma edge_carrier2 (n : ℕ) :
    edge (!(stage n)) (center n 2) (radius n) = envelopeEdge n := by
  simp [edge, center, vertex, orient_not, envelopeEdge, centerSize]
  ring

private lemma piece_vertical (n : ℕ) (k : Fin 3) (t : ℝ) :
    sectionValue (piece n k) 0 t = regularPiece n k t -
      jumpSize n * step (t - edge (!(stage n)) (center n k) (radius n)) := by
  unfold piece regularPiece
  split
  · rw [carrier, triangle_vertical _ _ (radius_pos n)]
    congr 2
    simp [jumpSize, radius, orient, *]
    ring
  · rw [cell_vertical _ _ (radius_pos n)]
    congr 2
    simp [jumpSize, radius, orient, *]
    ring

private lemma regularPiece_lip (n : ℕ) (k : Fin 3) : LipBound 10 (regularPiece n k) := by
  have heq : regularPiece n k = if stage n then
      regularTriangle (!(stage n)) (center n k) (radius n) else
      regularCell (!(stage n)) (center n k) (radius n) := by
    ext t
    unfold regularPiece
    split <;> rfl
  rw [heq]
  cases h : stage n
  · exact regularCell_lip true (center n k) (radius n)
  · exact (regularTriangle_lip false (center n k) (radius n)).mono (by norm_num)

private lemma step_locally_constant {x : ℝ} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, step y = step x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hev : ∀ᶠ y in 𝓝 x, y < 0 := Iio_mem_nhds h
    exact hev.mono (fun y hy => by simp [step, h, hy])
  · have hev : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds h
    exact hev.mono (fun y hy => by simp [step, not_lt.mpr h.le, not_lt.mpr hy.le])

private lemma regularPiece_flat (n : ℕ) (k : Fin 3) (t : ℝ) (ht : t ∉ projectionWindow 0 n k) :
    ∀ᶠ y in 𝓝 t, regularPiece n k y = regularPiece n k t := by
  have he : t - edge (!(stage n)) (center n k) (radius n) ≠ 0 := by
    intro h
    apply ht
    have ht' : t = (center n k).1 + orient (!(stage n)) * radius n := sub_eq_zero.mp h
    change |t - projectedCenter 0 n k| ≤ _
    rw [ht']
    simp only [projectedCenter, proj, zero_mul, sub_zero, add_sub_cancel_left, abs_zero,
      add_zero, mul_one]
    have hr := (radius_pos n).le
    cases hs : stage n <;> simp [orient, abs_of_nonneg hr] <;> linarith
  have hev : ∀ᶠ y in 𝓝 t, step (y - edge (!(stage n)) (center n k) (radius n)) =
      step (t - edge (!(stage n)) (center n k) (radius n)) :=
    (continuous_id.sub continuous_const).continuousAt (step_locally_constant he)
  filter_upwards [hev, piece_flat ht] with y hy hp
  have h1 := piece_vertical n k t
  have h2 := piece_vertical n k y
  rw [hy, hp] at h2
  linarith

private lemma regularRay_lip (k : Fin 3) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s : Finset ℕ,
    LipBound L (fun t => ∑ n ∈ s, regularPiece n k t) := by
  have hk : projVertex 0 k ≠ 0 := by fin_cases k <;> norm_num [projVertex, proj, vertex]
  obtain ⟨N, hN⟩ := window_separation 0 k hk
  refine ⟨((N + 1 : ℕ) : ℝ) * 10, by positivity, ?_⟩
  intro s
  exact finite_lip_of_active s (by norm_num) (fun n _ => regularPiece_lip n k)
    (fun n => projectionWindow 0 n k) (N + 1) (window_card hN s)
    (fun n _ t ht => regularPiece_flat n k t ht)

private def regularPartial (N : ℕ) (t : ℝ) : ℝ :=
  regularCell true 0 1 t + ∑ n ∈ Finset.range N, ∑ k : Fin 3, regularPiece n k t

private lemma partial_vertical (N : ℕ) (t : ℝ) :
    partialValue N 0 t = regularPartial N t +
      2 * jumpSize N * step (t - envelopeEdge N) := by
  induction N with
  | zero =>
    simp only [partialValue, regularPartial, Finset.sum_range_zero, add_zero]
    rw [show sectionValue base 0 t = sectionValue (cell true 0 1) 0 t by rfl,
      cell_vertical true 0 (by norm_num) t]
    norm_num [jumpSize, stage, orient, edge, envelopeEdge, envelope]
    ring
  | succ N ih =>
    have hval : partialValue (N + 1) 0 t = partialValue N 0 t + sectionValue (layer N) 0 t := by
      simp only [partialValue, Finset.sum_range_succ]
      ring
    have hreg : regularPartial (N + 1) t = regularPartial N t + ∑ k : Fin 3, regularPiece N k t
      := by
      simp only [regularPartial, Finset.sum_range_succ]
      ring
    rw [hval, hreg, ih, layer_formula]
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
    change _ + (sectionValue (piece N 0) 0 t +
      (sectionValue (piece N 1) 0 t + sectionValue (piece N 2) 0 t)) =
      regularPartial N t + (regularPiece N 0 t + (regularPiece N 1 t + regularPiece N 2 t)) + _
    rw [piece_vertical, piece_vertical, piece_vertical, edge_carrier0, edge_carrier1,
      edge_carrier2, jumpSize_succ]
    ring

private lemma jumpSize_bound (N : ℕ) (t : ℝ) : |2 * jumpSize N * step (t - envelopeEdge N)| ≤
    3 * (1 / 2 : ℝ) ^ N := by
  have hs : |step (t - envelopeEdge N)| ≤ 1 := by unfold step; split <;> norm_num
  have ho : |orient (stage N)| = 1 := by cases h : stage N <;> norm_num [orient]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), jumpSize, abs_mul, abs_mul,
    abs_neg, ho,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 7), abs_of_nonneg (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N, abs_nonneg (step (t - envelopeEdge N))]

private lemma regularPartial_limit (t : ℝ) :
    Tendsto (fun N => regularPartial N t) atTop (𝓝 (sectionValue candidate 0 t)) := by
  have hz : Tendsto (fun N => 2 * jumpSize N * step (t - envelopeEdge N)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N => by simpa only [Real.norm_eq_abs] using jumpSize_bound N t)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
  have heq : (fun N => regularPartial N t) =
      (fun N => partialValue N 0 t - 2 * jumpSize N * step (t - envelopeEdge N)) := by
    ext N
    rw [partial_vertical]
    ring
  rw [heq]
  simpa only [sub_zero] using (partialValue_limit 0 t).sub hz

private lemma vertical_candidate_lip : ∃ K : ℝ, LipBound K (sectionValue candidate 0) := by
  obtain ⟨L0, hL0, h0⟩ := regularRay_lip 0
  obtain ⟨L1, hL1, h1⟩ := regularRay_lip 1
  obtain ⟨L2, hL2, h2⟩ := regularRay_lip 2
  refine ⟨10 + (L0 + L1 + L2), lip_limit (f := regularPartial) ?_ regularPartial_limit⟩
  intro N
  have h := (regularCell_lip true 0 1).add
    (((h0 (Finset.range N)).add (h1 (Finset.range N))).add (h2 (Finset.range N)))
  convert h using 1
  ext t
  simp only [regularPartial, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_add_distrib]
  change regularCell true 0 1 t +
    (∑ n ∈ Finset.range N, regularPiece n 0 t +
    (∑ n ∈ Finset.range N, regularPiece n 1 t + ∑ n ∈ Finset.range N, regularPiece n 2 t)) = _
  ring

private lemma sectionValue_rotate {m : ℝ} (hm : m + 1 ≠ 0) (t : ℝ) :
    sectionValue candidate m t = |m + 1|⁻¹ *
      sectionValue candidate (-(m + 1)⁻¹) (-t / (m + 1)) := by
  unfold sectionValue
  rw [section_rotate candidate_rotate hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma sectionValue_unrotate {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    sectionValue candidate m t = |m|⁻¹ * sectionValue candidate (-(m + 1) / m) (t / m) := by
  unfold sectionValue
  rw [section_unrotate candidate_unrotate hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma transfer_rotate {m : ℝ} (hm : m + 1 ≠ 0)
    (h : ∃ K : ℝ, LipBound K (sectionValue candidate (-(m + 1)⁻¹))) :
    ∃ K : ℝ, LipBound K (sectionValue candidate m) := by
  obtain ⟨K, hK⟩ := h
  have h := (hK.affine (-(m + 1)⁻¹) 0).mul |m + 1|⁻¹
  refine ⟨|(|m + 1|⁻¹)| * (K * |-(m + 1)⁻¹|), ?_⟩
  convert h using 1
  ext t
  rw [sectionValue_rotate hm]
  congr 2
  ring

private lemma transfer_unrotate {m : ℝ} (hm : m ≠ 0)
    (h : ∃ K : ℝ, LipBound K (sectionValue candidate (-(m + 1) / m))) :
    ∃ K : ℝ, LipBound K (sectionValue candidate m) := by
  obtain ⟨K, hK⟩ := h
  have h := (hK.affine m⁻¹ 0).mul |m|⁻¹
  refine ⟨|(|m|⁻¹)| * (K * |m⁻¹|), ?_⟩
  convert h using 1
  ext t
  rw [sectionValue_unrotate hm]
  congr 2
  ring

private lemma all_slopes (m : ℝ) : ∃ K : ℝ, LipBound K (sectionValue candidate m) := by
  by_cases hm : m = 0
  · simpa only [hm] using vertical_candidate_lip
  by_cases hm1 : m = -1
  · subst m
    apply transfer_unrotate (by norm_num)
    simpa only [neg_add_cancel, neg_zero, zero_div] using vertical_candidate_lip
  by_cases ha : m = 1
  · simpa only [ha] using axis_candidate_lip
  by_cases hb : m = -2
  · subst m
    apply transfer_rotate (by norm_num)
    norm_num
    exact axis_candidate_lip
  by_cases hc : m = -(1 / 2)
  · subst m
    apply transfer_unrotate (by norm_num)
    norm_num
    exact axis_candidate_lip
  apply generic_candidate_lip hm (by intro h; apply hm1; linarith)
  intro k
  fin_cases k <;> norm_num [projVertex, proj, vertex]
  · intro h; apply hb; linarith
  · intro h; apply hc; linarith
  · intro h; apply ha; linarith

private lemma piece_area_le (n : ℕ) (k : Fin 3) :
    volume (piece n k) ≤ ENNReal.ofReal (16 * radius n ^ 2) :=
  (measure_mono (piece_subset n k)).trans (triangle_area_le _ _ (radius_pos n).le)

private lemma layer_area_le (n : ℕ) : volume (layer n) ≤ ENNReal.ofReal (48 * (1 / 2 : ℝ) ^ n) := by
  have hr := (radius_pos n).le
  have hbound : radius n ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
    have h1 := radius_le_one n
    have h2 := radius_le n
    nlinarith
  calc
    volume (layer n) ≤ ∑ k : Fin 3, volume (piece n k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin 3, ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ n) := Finset.sum_le_sum fun k _ =>
      (piece_area_le n k).trans (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
      simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private lemma candidate_area_finite : volume candidate < ∞ := by
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (48 * (1 / 2 : ℝ) ^ n) = ENNReal.ofReal 96 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_two.mul_left 48), tsum_mul_left, tsum_geometric_two]
    norm_num
  have hb : volume base ≤ ENNReal.ofReal 16 := by
    exact (measure_mono (show base ⊆ triangle true 0 1 from sdiff_subset)).trans
      (by simpa only [one_pow, mul_one] using triangle_area_le true 0 (by norm_num : (0 : ℝ) ≤ 1))
  have h : volume candidate ≤ ENNReal.ofReal 112 := by
    calc
      _ ≤ volume base + volume (⋃ n, layer n) := measure_union_le _ _
      _ ≤ ENNReal.ofReal 16 + ∑' n, volume (layer n) := add_le_add hb (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal 16 + ∑' n : ℕ, ENNReal.ofReal (48 * (1 / 2 : ℝ) ^ n) :=
        add_le_add le_rfl (tsum_le_tsum layer_area_le)
      _ = _ := by rw [hgeom]; norm_num
  exact h.trans_lt ENNReal.ofReal_lt_top

private lemma rectangle_subset_base :
    Ioo (-(3 / 4) : ℝ) (-(1 / 2)) ×ˢ Ioo (0 : ℝ) (1 / 8) ⊆ base := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  change (x,y) ∈ triangle true 0 1 ∧
    (x,y) ∉ triangle false 0 (2 * 1 / 7) ∪ ⋃ k : Fin 3, foot false 0 (2 * 1 / 7) (1 / 7) k
  constructor
  · simp only [triangle, ↓reduceIte, coord, Prod.fst_zero, Prod.snd_zero, neg_zero,
      sub_self, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, sub_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, forall_const, mem_ofPred_eq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (h | h)
    · have h0 := h 0
      norm_num [triangle, coord] at h0
      linarith
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      fin_cases k
      · have h1 := hk 1
        norm_num [foot, triangle, coord, footCenter, orient, vertex] at h1
        linarith
      · have h2 := hk 2
        norm_num [foot, triangle, coord, footCenter, orient, vertex] at h2
        linarith
      · have h1 := hk 1
        norm_num [foot, triangle, coord, footCenter, orient, vertex] at h1
        linarith

private lemma candidate_area_pos : 0 < volume candidate := by
  have hs : Ioo (-(3 / 4) : ℝ) (-(1 / 2)) ×ˢ Ioo (0 : ℝ) (1 / 8) ⊆ candidate :=
    rectangle_subset_base.trans subset_union_left
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private lemma lineSectionLength_sloped {ω : Plane} (hω : ω.1 ^ 2 + ω.2 ^ 2 = 1)
    (h1 : ω.1 ≠ 0) (t : ℝ) :
    lineSectionLength candidate ω t = ENNReal.ofReal |ω.1|⁻¹ *
      sectionMeasure candidate (-ω.2 / ω.1) (t / ω.1) := by
  have he : {s : ℝ | (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ candidate} =
      {s : ℝ | ω.1 * s + t * ω.2 ∈ sectionSet candidate (-ω.2 / ω.1) (t / ω.1)} := by
    ext s
    have hp : (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) =
        (t / ω.1 + (-ω.2 / ω.1) * (ω.1 * s + t * ω.2), ω.1 * s + t * ω.2) := by
      ext
      · field_simp
        nlinarith [congrArg (fun a : ℝ => t * a) hω]
      · ring
    change (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ candidate ↔ _
    rw [hp]
    rfl
  unfold lineSectionLength
  rw [he, measure_affine_preimage _ h1]
  rfl

private lemma lineSectionLength_horizontal {ω : Plane} (h1 : ω.1 = 0) (h2 : ω.2 ≠ 0) (t : ℝ) :
    lineSectionLength candidate ω t = ENNReal.ofReal |ω.2|⁻¹ * sectionMeasure candidate 0 (t *
      ω.2) := by
  have he : {s : ℝ | (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ candidate} =
      {s : ℝ | ω.2 * s - t * ω.2 ∈ sectionSet candidate 0 (t * ω.2)} := by
    ext s
    change (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ candidate ↔ _
    rw [candidate_rotate]
    have hp : rotate (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) =
        (t * ω.2 + 0 * (ω.2 * s - t * ω.2), ω.2 * s - t * ω.2) := by
      ext <;> simp [rotate, h1]
      ring
    rw [hp]
    rfl
  unfold lineSectionLength
  rw [he]
  simpa only [sub_eq_add_neg, neg_mul, sectionMeasure] using
    measure_affine_preimage (sectionSet candidate 0 (t * ω.2)) h2 (-(t * ω.2))

private lemma all_directions (ω : Plane) (hω : ω.1 ^ 2 + ω.2 ^ 2 = 1) :
    (∀ t, lineSectionLength candidate ω t < ∞) ∧
      ∃ K : ℝ≥0, LipschitzWith K (fun t => (lineSectionLength candidate ω t).toReal) := by
  by_cases h1 : ω.1 = 0
  · have h2 : ω.2 ≠ 0 := by intro h; rw [h1, h] at hω; norm_num at hω
    constructor
    · intro t
      rw [lineSectionLength_horizontal h1 h2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (candidate_section_finite 0 (t * ω.2)).lt_top
    · obtain ⟨K, hK⟩ := vertical_candidate_lip
      have h := (hK.affine ω.2 0).mul |ω.2|⁻¹
      refine ⟨Real.toNNReal (|(|ω.2|⁻¹)| * (K * |ω.2|)),
        (show LipBound (|(|ω.2|⁻¹)| * (K * |ω.2|))
          (fun t => (lineSectionLength candidate ω t).toReal) from ?_).lipschitz⟩
      convert h using 1
      ext t
      rw [lineSectionLength_horizontal h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
        positivity)]
      rw [show ω.2 * t + 0 = t * ω.2 by ring]
      rfl
  · constructor
    · intro t
      rw [lineSectionLength_sloped hω h1]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (candidate_section_finite (-ω.2 / ω.1) (t / ω.1)).lt_top
    · obtain ⟨K, hK⟩ := all_slopes (-ω.2 / ω.1)
      have h := (hK.affine ω.1⁻¹ 0).mul |ω.1|⁻¹
      refine ⟨Real.toNNReal (|(|ω.1|⁻¹)| * (K * |ω.1⁻¹|)),
        (show LipBound (|(|ω.1|⁻¹)| * (K * |ω.1⁻¹|))
          (fun t => (lineSectionLength candidate ω t).toReal) from ?_).lipschitz⟩
      convert h using 1
      ext t
      rw [lineSectionLength_sloped hω h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rw [show ω.1⁻¹ * t + 0 = t / ω.1 by ring]
      rfl

end

end Construction

private def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ => ℝ)

private lemma planeCoordinates_measurePreserving : MeasurePreserving planeCoordinates :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_piFinTwo fun _ => ℝ)

private lemma norm_toLp_pair_eq_one_iff (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]

private lemma lineSectionLength_eq_sectionalVolume (E : Set (ℝ × ℝ)) (ω : ℝ × ℝ)
    (hω : ω.1 ^ 2 + ω.2 ^ 2 = 1) (t : ℝ) :
    lineSectionLength E ω t = sectionalVolume (planeCoordinates ⁻¹' E)
      (WithLp.toLp 2 ![ω.1, ω.2]) t := by
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω.1, ω.2]
  let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-ω.2, ω.1]
  let line (s : ℝ) := t • ξ + s • η
  have hξ : ‖ξ‖ = 1 := (norm_toLp_pair_eq_one_iff _ _).mpr hω
  have hη : ‖η‖ = 1 := (norm_toLp_pair_eq_one_iff _ _).mpr (by simpa [add_comm] using hω)
  have hortho : inner ℝ ξ η = 0 := by
    simp [ξ, η, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hline : Isometry line := by
    refine Isometry.of_dist_eq fun s u => ?_
    have hsub : line s - line u = (s - u) • η := by
      simp only [line, add_sub_add_comm, sub_self, zero_add, sub_smul]
    rw [dist_eq_norm, hsub, norm_smul, hη, mul_one, Real.dist_eq, Real.norm_eq_abs]
  have hrange : {x | inner ℝ x ξ = t} = range line :=
    MathlibExt.Analysis.IntegralGeometry.RadonLineAgreement.line_set_eq_range hξ hη hortho t
  have hvol : (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  change lineSectionLength E ω t = Measure.euclideanHausdorffMeasure 1
    ((planeCoordinates ⁻¹' E) ∩ {x | inner ℝ x ξ = t})
  rw [hrange, ← hline.euclideanHausdorffMeasure_preimage, hvol, lineSectionLength]
  congr 1
  ext s
  change (t * ω.1 - s * ω.2, t * ω.2 + s * ω.1) ∈ E ↔ ((line s) 0, (line s) 1) ∈ E
  simp [line, ξ, η, sub_eq_add_neg, mul_neg]

/-- There is a Lebesgue-measurable set in the Euclidean plane of positive finite area.
For every unit normal, its line sections have finite length at every offset, and their lengths
are Lipschitz as a function of the offset. The Lipschitz constant may depend on the normal. -/
public theorem exists_set_lipschitz_radon :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet E volume ∧
      0 < volume E ∧ volume E < ∞ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        (∀ t : ℝ, sectionalVolume E ξ t < ∞) ∧
        ∃ C : ℝ≥0, LipschitzWith C (fun t : ℝ => (sectionalVolume E ξ t).toReal) := by
  refine ⟨planeCoordinates ⁻¹' Construction.candidate,
    (Construction.measurable_candidate.preimage planeCoordinates.measurable).nullMeasurableSet,
    ?_, ?_, ?_⟩
  · simpa only [planeCoordinates_measurePreserving.measure_preimage_equiv] using
      Construction.candidate_area_pos
  · simpa only [planeCoordinates_measurePreserving.measure_preimage_equiv] using
      Construction.candidate_area_finite
  · intro ξ hξ
    have hcoords : WithLp.toLp 2 ![ξ 0, ξ 1] = ξ := by
      ext i
      fin_cases i <;> rfl
    have hunit : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 :=
      (norm_toLp_pair_eq_one_iff _ _).mp (hcoords.symm ▸ hξ)
    have hsection (t : ℝ) :=
      (lineSectionLength_eq_sectionalVolume Construction.candidate (ξ 0, ξ 1) hunit t).trans
        (congrArg (fun v => sectionalVolume (planeCoordinates ⁻¹' Construction.candidate) v t)
          hcoords)
    simpa only [hsection] using Construction.all_directions (ξ 0, ξ 1) hunit

end MetaMathlibExt
