/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
public import MathlibExt.Geometry.VerticalRayParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic


/-!
# Separation by the parity of vertical-ray crossings

The vertical ray is used only off the polygon and away from every vertex abscissa. The crossing
count indexes the polygon's actual cyclic edges, including its last-to-first edge.

Endpoint corrections show that, near each point of the complement, the crossing count modulo two
is constant on points whose abscissa differs from every vertex abscissa. The corrections cancel
around the cycle, and such points are dense. Simplicity isolates the relative interior
of an edge, giving opposite parities above and below it and therefore distinct components.

Source: J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≥2.
-/

public section

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared
open Set Filter
open scoped Topology

private def rayNumerator (a b q : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (a.2 - q.2) + (q.1 - a.1) * (b.2 - a.2)
private theorem ray_crossing_sorted {a b q : ℝ × ℝ} (hab : a.1 < b.1)
    (ha : q.1 ≠ a.1) (hb : q.1 ≠ b.1) :
    (∃ p ∈ segment ℝ a b, p.1 = q.1 ∧ q.2 < p.2) ↔
      a.1 < q.1 ∧ q.1 < b.1 ∧ 0 < rayNumerator a b q := by
  constructor
  · rintro ⟨p, ⟨s, t, hs, ht, hst, hp⟩, hpx, hpy⟩
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    change s * a.1 + t * b.1 = p.1 at hp1
    change s * a.2 + t * b.2 = p.2 at hp2
    have hs' : s = 1 - t := by linarith
    rw [hs'] at hp1 hp2
    have ht1 : t ≤ 1 := by linarith
    have hleft : a.1 ≤ q.1 := by nlinarith
    have hright : q.1 ≤ b.1 := by nlinarith
    refine ⟨lt_of_le_of_ne hleft (Ne.symm ha), lt_of_le_of_ne hright hb, ?_⟩
    have hD : rayNumerator a b q = (b.1 - a.1) * (p.2 - q.2) := by
      dsimp [rayNumerator]
      rw [← hpx, ← hp1, ← hp2]
      ring
    rw [hD]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hpy)
  · rintro ⟨hleft, hright, hD⟩
    let t := (q.1 - a.1) / (b.1 - a.1)
    have ht0 : 0 ≤ t := (div_pos (sub_pos.mpr hleft) (sub_pos.mpr hab)).le
    have ht1 : t ≤ 1 := ((div_lt_one (sub_pos.mpr hab)).mpr
      (by linarith : q.1 - a.1 < b.1 - a.1)).le
    let p := (1 - t) • a + t • b
    have hp1 : p.1 = q.1 := by
      change (1 - t) * a.1 + t * b.1 = q.1
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
      ring
    refine ⟨p, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, hp1, ?_⟩
    have hD' : rayNumerator a b q = (b.1 - a.1) * (p.2 - q.2) := by
      change rayNumerator a b q = (b.1 - a.1) * ((1 - t) * a.2 + t * b.2 - q.2)
      dsimp [rayNumerator, t]
      field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
      ring
    rw [hD'] at hD
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hab)).mp hD)

private theorem segment_sorted {a b q : ℝ × ℝ} (hab : a.1 < b.1) :
    q ∈ segment ℝ a b ↔ a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧ rayNumerator a b q = 0 := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, hp⟩
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    change s * a.1 + t * b.1 = q.1 at hp1
    change s * a.2 + t * b.2 = q.2 at hp2
    have hs' : s = 1 - t := by linarith
    rw [hs'] at hp1 hp2
    have ht1 : t ≤ 1 := by linarith
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    dsimp [rayNumerator]
    rw [← hp1, ← hp2]
    ring
  · rintro ⟨hleft, hright, hD⟩
    let t := (q.1 - a.1) / (b.1 - a.1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hleft) (sub_pos.mpr hab).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply Prod.ext
    · change (1 - t) * a.1 + t * b.1 = q.1
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
      ring
    · change (1 - t) * a.2 + t * b.2 = q.2
      dsimp [t]
      apply (mul_right_inj' (sub_ne_zero.mpr (Ne.symm hab.ne))).mp
      dsimp [rayNumerator] at hD
      field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
      nlinarith [hD]

private noncomputable def crossingIndicator (a b r : ℝ × ℝ) : ZMod 2 := by
  classical
  exact if ∃ p ∈ segment ℝ a b, p.1 = r.1 ∧ r.2 < p.2 then 1 else 0

private noncomputable def vertexCut (a q r : ℝ × ℝ) : ZMod 2 := by
  classical
  exact if a.1 = q.1 ∧ q.2 < a.2 ∧ r.1 < a.1 then 1 else 0

private theorem corrected_crossing_sorted {a b q : ℝ × ℝ} (hab : a.1 < b.1)
    (hq : q ∉ segment ℝ a b) :
    ∃ c : ZMod 2, ∀ᶠ r in 𝓝 q, r.1 ≠ a.1 → r.1 ≠ b.1 →
      crossingIndicator a b r + vertexCut a q r + vertexCut b q r = c := by
  classical
  have hd : Continuous (rayNumerator a b) := by unfold rayNumerator; fun_prop
  rcases lt_trichotomy q.1 a.1 with hleft | hleft | hleft
  · refine ⟨0, ?_⟩
    have he := (isOpen_lt continuous_fst continuous_const).mem_nhds hleft
    filter_upwards [he] with r hr
    intro hra hrb
    simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
    simp [vertexCut, hleft.ne', (hleft.trans hab).ne', not_lt_of_ge hr.le]
  · have hqa : a.1 = q.1 := hleft.symm
    have hqb : b.1 ≠ q.1 := by rw [hleft]; exact hab.ne'
    have hy : q.2 ≠ a.2 := by
      intro hy
      apply hq
      rw [Prod.ext hleft hy]
      exact left_mem_segment _ _ _
    have hB : ∀ᶠ r : ℝ × ℝ in 𝓝 q, r.1 < b.1 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds
      (hleft ▸ hab : q.1 < b.1)
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hD : 0 < rayNumerator a b q := by
        dsimp [rayNumerator]
        rw [hleft]
        nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hy)]
      have he := (isOpen_lt continuous_const hd).mem_nhds hD
      refine ⟨1, ?_⟩
      filter_upwards [he, hB] with r hrD hrB
      intro hra hrb
      simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
      rcases lt_or_gt_of_ne hra with hr | hr
      · rw [← hleft] at hr
        simp [vertexCut, hqa, hqb, hy, hrD, hrB, hr, not_lt_of_ge hr.le]
      · rw [← hleft] at hr
        simp [vertexCut, hqa, hqb, hy, hrD, hrB, hr, not_lt_of_ge hr.le]
    · have hD : rayNumerator a b q < 0 := by
        dsimp [rayNumerator]
        rw [hleft]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hy)]
      have he := (isOpen_lt hd continuous_const).mem_nhds hD
      refine ⟨0, ?_⟩
      filter_upwards [he] with r hrD
      intro hra hrb
      simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
      simp [vertexCut, hqa, hqb, not_lt_of_ge hy.le, not_lt_of_ge hrD.le]
  · rcases lt_trichotomy q.1 b.1 with hright | hright | hright
    · have hqa : a.1 ≠ q.1 := hleft.ne
      have hqb : b.1 ≠ q.1 := hright.ne'
      have hDne : rayNumerator a b q ≠ 0 := by
        intro hD
        exact hq ((segment_sorted hab).mpr ⟨hleft.le, hright.le, hD⟩)
      have hA := (isOpen_lt continuous_const continuous_fst).mem_nhds hleft
      have hB := (isOpen_lt continuous_fst continuous_const).mem_nhds hright
      rcases lt_or_gt_of_ne hDne with hD | hD
      · have he := (isOpen_lt hd continuous_const).mem_nhds hD
        refine ⟨0, ?_⟩
        filter_upwards [he] with r hrD
        intro hra hrb
        simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
        simp [vertexCut, hqa, hqb, not_lt_of_ge hrD.le]
      · have he := (isOpen_lt continuous_const hd).mem_nhds hD
        refine ⟨1, ?_⟩
        filter_upwards [he, hA, hB] with r hrD hrA hrB
        intro hra hrb
        simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
        simp [vertexCut, hqa, hqb, hrD, hrA, hrB]
    · have hqa : a.1 ≠ q.1 := hleft.ne
      have hqb : b.1 = q.1 := hright.symm
      have hy : q.2 ≠ b.2 := by
        intro hy
        apply hq
        rw [Prod.ext hright hy]
        exact right_mem_segment _ _ _
      have hA := (isOpen_lt continuous_const continuous_fst).mem_nhds hleft
      rcases lt_or_gt_of_ne hy with hy | hy
      · have hD : 0 < rayNumerator a b q := by
          dsimp [rayNumerator]
          rw [hright]
          nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hy)]
        have he := (isOpen_lt continuous_const hd).mem_nhds hD
        refine ⟨0, ?_⟩
        filter_upwards [he, hA] with r hrD hrA
        intro hra hrb
        simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
        rcases lt_or_gt_of_ne hrb with hr | hr
        · rw [← hright] at hr
          norm_num [vertexCut, hqa, hqb, hy, hrD, hrA, hr]
          exact ZMod.natCast_self 2
        · rw [← hright] at hr
          simp [vertexCut, hqa, hqb, hy, hrD, hrA, not_lt_of_ge hr.le]
      · have hD : rayNumerator a b q < 0 := by
          dsimp [rayNumerator]
          rw [hright]
          nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hy)]
        have he := (isOpen_lt hd continuous_const).mem_nhds hD
        refine ⟨0, ?_⟩
        filter_upwards [he] with r hrD
        intro hra hrb
        simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
        simp [vertexCut, hqa, hqb, not_lt_of_ge hy.le, not_lt_of_ge hrD.le]
    · have he := (isOpen_lt continuous_const continuous_fst).mem_nhds hright
      refine ⟨0, ?_⟩
      filter_upwards [he] with r hr
      intro hra hrb
      simp only [crossingIndicator, ray_crossing_sorted hab hra hrb]
      simp [vertexCut, hleft.ne, hright.ne, not_lt_of_ge hr.le]

private theorem corrected_crossing {a b q : ℝ × ℝ} (hq : q ∉ segment ℝ a b) :
    ∃ c : ZMod 2, ∀ᶠ r in 𝓝 q, r.1 ≠ a.1 → r.1 ≠ b.1 →
      crossingIndicator a b r + vertexCut a q r + vertexCut b q r = c := by
  classical
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · exact corrected_crossing_sorted hab hq
  · have hn : ∀ r : ℝ × ℝ, r.1 ≠ a.1 → crossingIndicator a b r = 0 := by
      intro r hra
      rw [crossingIndicator, ite_eq_right]
      rintro ⟨p, ⟨s, t, _, _, hst, hp⟩, hpr, _⟩
      have hp1 := congrArg Prod.fst hp
      change s * a.1 + t * b.1 = p.1 at hp1
      rw [hab, ← add_mul, hst, one_mul] at hp1
      exact hra (hpr.symm.trans hp1.symm |>.trans hab.symm)
    refine ⟨0, Filter.Eventually.of_forall ?_⟩
    intro r hra hrb
    rw [hn r hra, zero_add]
    by_cases hqa : a.1 = q.1
    · have hqb : b.1 = q.1 := hab.symm.trans hqa
      have hiff : q.2 < a.2 ↔ q.2 < b.2 := by
        have hq' : q.2 ∉ segment ℝ a.2 b.2 := by
          intro hm
          have hmem := Set.mem_image_of_mem (fun y : ℝ ↦ (q.1, y)) hm
          rw [Prod.image_mk_segment_right] at hmem
          apply hq
          have hA : (q.1, a.2) = a := Prod.ext hqa.symm rfl
          have hB : (q.1, b.2) = b := Prod.ext hqb.symm rfl
          simpa only [hA, hB, Prod.eta] using hmem
        rw [segment_eq_uIcc, Set.mem_uIcc] at hq'
        constructor
        · intro hy
          by_contra hne
          exact hq' (Or.inr ⟨le_of_not_gt hne, hy.le⟩)
        · intro hy
          by_contra hne
          exact hq' (Or.inl ⟨le_of_not_gt hne, hy.le⟩)
      simp only [vertexCut, hqa, hqb, true_and, ← hiff]
      split_ifs
      · rw [one_add_one_eq_two]
        exact ZMod.natCast_self 2
      · exact add_zero 0
    · have hqb : b.1 ≠ q.1 := fun hqb ↦ hqa (hab.trans hqb)
      simp [vertexCut, hqa, hqb]
  · have hq' : q ∉ segment ℝ b a := by simpa only [segment_symm ℝ b a] using hq
    obtain ⟨c, hc⟩ := corrected_crossing_sorted hab hq'
    refine ⟨c, hc.mono ?_⟩
    intro r hr hra hrb
    have hcross : crossingIndicator a b r = crossingIndicator b a r := by
      simp only [crossingIndicator, segment_symm ℝ a b]
    rw [hcross, add_right_comm]
    exact hr hrb hra

private noncomputable def crossingSum {n : ℕ} (v : Fin n → ℝ × ℝ) (r : ℝ × ℝ) : ZMod 2 :=
  ∑ i, crossingIndicator (v i) (v (finRotate n i)) r

private theorem crossingSum_local {n : ℕ} {v : Fin n → ℝ × ℝ} {q : ℝ × ℝ}
    (hq : q ∈ (⋃ i, edge v i)ᶜ) :
    ∃ c : ZMod 2, ∀ᶠ r in 𝓝 q, (∀ j, r.1 ≠ (v j).1) → crossingSum v r = c := by
  classical
  have hq' : ∀ i, q ∉ segment ℝ (v i) (v (finRotate n i)) := by
    intro i hi
    exact hq (Set.mem_iUnion.mpr ⟨i, hi⟩)
  choose c hc using fun i ↦ corrected_crossing (hq' i)
  refine ⟨∑ i, c i, ?_⟩
  have he := Filter.eventually_all.mpr hc
  filter_upwards [he] with r hr
  intro hreg
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ ↦ hr i (hreg i) (hreg (finRotate n i)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate n) (fun i ↦ vertexCut (v i) q r), add_assoc] at hsum
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [← two_mul, htwo, zero_mul, add_zero] at hsum
  exact hsum

private theorem regular_dense {n : ℕ} (v : Fin n → ℝ × ℝ) :
    Dense {q : ℝ × ℝ | ∀ j, q.1 ≠ (v j).1} := by
  classical
  rw [Metric.dense_iff]
  intro q ε hε
  obtain ⟨x, hx, hn⟩ := (Set.Ioo_infinite (by linarith : q.1 - ε < q.1 + ε)).exists_notMem_finite
    (Set.finite_range (fun j ↦ (v j).1))
  refine ⟨(x, q.2), ?_, ?_⟩
  · change dist (x, q.2) q < ε
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro j hj
    exact hn ⟨j, hj.symm⟩

private theorem component_label_of_dense_local {X α : Type*} [TopologicalSpace X]
    {s d : Set X} {label : X → α} (hd : Dense d)
    (hloc : ∀ q ∈ s, ∃ c, ∀ᶠ r in 𝓝 q, r ∈ d → label r = c)
    {p q : X} (hp : p ∈ s ∧ p ∈ d) (hq : q ∈ s ∧ q ∈ d)
    (hcomp : q ∈ connectedComponentIn s p) : label p = label q := by
  classical
  let f : s → α := fun x ↦ Classical.choose (hloc x x.property)
  have hf : ∀ x : s, ∀ᶠ r in 𝓝 (x : X), r ∈ d → label r = f x :=
    fun x ↦ Classical.choose_spec (hloc x x.property)
  have hlocal : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp (hf x)
    refine ⟨Subtype.val ⁻¹' U, hUopen.preimage continuous_subtype_val, hxU, ?_⟩
    intro y hy
    obtain ⟨V, hV, hVopen, hyV⟩ := mem_nhds_iff.mp (hf y)
    obtain ⟨r, hr, hrd⟩ := hd.inter_open_nonempty (U ∩ V) (hUopen.inter hVopen)
      ⟨y, hy, hyV⟩
    exact (hV hr.2 hrd).symm.trans (hU hr.1 hrd)
  have hfp : label p = f ⟨p, hp.1⟩ := (hf ⟨p, hp.1⟩).self_of_nhds hp.2
  have hfq : label q = f ⟨q, hq.1⟩ := (hf ⟨q, hq.1⟩).self_of_nhds hq.2
  rw [connectedComponentIn_eq_image hp.1] at hcomp
  obtain ⟨y, hy, heq⟩ := hcomp
  have heqy : y = (⟨q, hq.1⟩ : s) := Subtype.ext heq
  rw [heqy] at hy
  exact hfp.trans ((hlocal.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hy).trans hfq.symm)

private theorem crossingSum_component {n : ℕ} {v : Fin n → ℝ × ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ (⋃ i, edge v i)ᶜ ∧
      ∀ j, p.1 ≠ (v j).1)
    (hq : q ∈ (⋃ i, edge v i)ᶜ ∧
      ∀ j, q.1 ≠ (v j).1)
    (hcomp : q ∈ connectedComponentIn
      (⋃ i, edge v i)ᶜ p) :
    crossingSum v p = crossingSum v q :=
  component_label_of_dense_local (regular_dense v) (fun _ h ↦ crossingSum_local h) hp hq hcomp

private theorem parity_eq_of_crossingSum_eq {n : ℕ} {v : Fin n → ℝ × ℝ} {p q : ℝ × ℝ}
    (hpq : crossingSum v p = crossingSum v q) :
    verticalRayParity (edge v) p =
      verticalRayParity (edge v) q := by
  classical
  have hsum : ∀ r, crossingSum v r =
      ((Finset.univ.filter fun i ↦ ∃ p ∈ edge v i,
        p.1 = r.1 ∧ r.2 < p.2).card : ZMod 2) := by
    intro r
    exact Finset.sum_boole _ _
  have hval := congrArg ZMod.val hpq
  rw [hsum p, hsum q, ZMod.val_natCast, ZMod.val_natCast] at hval
  unfold verticalRayParity
  rw [hval]


private theorem segment_vertical_unique {a b p q : ℝ × ℝ}
    (ha : p.1 ≠ a.1) (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b)
    (hx : p.1 = q.1) : p = q := by
  rcases hp with ⟨s, t, hs, ht, hst, hp⟩
  rcases hq with ⟨u, w, hu, hw, huw, hq⟩
  have hp1 := congrArg Prod.fst hp
  have hq1 := congrArg Prod.fst hq
  change s * a.1 + t * b.1 = p.1 at hp1
  change u * a.1 + w * b.1 = q.1 at hq1
  have hab : a.1 ≠ b.1 := by
    intro hab
    apply ha
    rw [hab, ← add_mul, hst, one_mul] at hp1
    exact hp1.symm.trans hab.symm
  have htw : t = w := by
    apply (mul_right_inj' (sub_ne_zero.mpr hab)).mp
    have hs' : s = 1 - t := by linarith
    have hu' : u = 1 - w := by linarith
    rw [hs'] at hp1
    rw [hu'] at hq1
    nlinarith
  have hsu : s = u := by linarith
  rw [hsu, htw] at hp
  exact hp.symm.trans hq

private theorem interior_edge_not_other {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hsimple : IsSimplePolygon v) {i j : Fin n} {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (v i) (v (finRotate n i)))
    (hreg : ∀ k, z.1 ≠ (v k).1) (hij : i ≠ j) : z ∉ edge v j := by
  intro hzj
  have hzi : z ∈ edge v i := openSegment_subset_segment _ _ _ hz
  have hi := hsimple.2.2 i j hij
  by_cases hji : j = finRotate n i
  · have hmem : z ∈ ({v j} : Set (ℝ × ℝ)) := hi.1 hji ▸ ⟨hzi, hzj⟩
    exact hreg j (congrArg Prod.fst (Set.mem_singleton_iff.mp hmem))
  · by_cases hij' : i = finRotate n j
    · have hmem : z ∈ ({v i} : Set (ℝ × ℝ)) := hi.2.1 hij' ▸ ⟨hzi, hzj⟩
      exact hreg i (congrArg Prod.fst (Set.mem_singleton_iff.mp hmem))
    · exact Set.disjoint_left.mp (hi.2.2 hji hij') hzi hzj

private theorem parity_ne_of_one_crossing {ι : Type*} [Fintype ι]
    {edges : ι → Set (ℝ × ℝ)} {p q : ℝ × ℝ} {i : ι}
    (hp : ¬ ∃ r ∈ edges i, r.1 = p.1 ∧ p.2 < r.2)
    (hq : ∃ r ∈ edges i, r.1 = q.1 ∧ q.2 < r.2)
    (hother : ∀ j, j ≠ i →
      ((∃ r ∈ edges j, r.1 = p.1 ∧ p.2 < r.2) ↔
      (∃ r ∈ edges j, r.1 = q.1 ∧ q.2 < r.2))) :
    verticalRayParity edges p ≠ verticalRayParity edges q := by
  classical
  let s := Finset.univ.filter fun j ↦ ∃ r ∈ edges j, r.1 = p.1 ∧ p.2 < r.2
  let t := Finset.univ.filter fun j ↦ ∃ r ∈ edges j, r.1 = q.1 ∧ q.2 < r.2
  have hi : i ∉ s := by simpa [s] using hp
  have hts : t = insert i s := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact iff_of_true hq (Or.inl trivial)
    · simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        hji, false_or]
      exact (hother j hji).symm
  have hcard : t.card = s.card + 1 := by rw [hts, Finset.card_insert_of_notMem hi]
  intro heq
  have hbool := congrArg (fun b : Bool ↦ b = true) heq
  change ((s.card % 2 == 1) = true) = ((t.card % 2 == 1) = true) at hbool
  simp only [beq_iff_eq] at hbool
  have hiff := Iff.of_eq hbool
  omega

private theorem other_edge_vertical_stable {n : ℕ} {v : Fin n → ℝ × ℝ}
    {j : Fin n} {z : ℝ × ℝ} (hreg : ∀ k, z.1 ≠ (v k).1) (hz : z ∉ edge v j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo 0 ε,
      (z.1, z.2 + h) ∉ edge v j ∧ (z.1, z.2 - h) ∉ edge v j ∧
      ((∃ p ∈ edge v j, p.1 = z.1 ∧ z.2 + h < p.2) ↔
        (∃ p ∈ edge v j, p.1 = z.1 ∧ z.2 - h < p.2)) := by
  classical
  by_cases hex : ∃ p ∈ edge v j, p.1 = z.1
  · obtain ⟨p, hp, hpx⟩ := hex
    have hunique : ∀ q ∈ edge v j, q.1 = z.1 → q = p := by
      intro q hq hqx
      exact segment_vertical_unique (fun heq ↦ hreg j (hqx.symm.trans heq)) hq hp
        (hqx.trans hpx.symm)
    have hpy : p.2 ≠ z.2 := by
      intro hpy
      exact hz (Prod.ext hpx hpy ▸ hp)
    rcases lt_or_gt_of_ne hpy with hlt | hgt
    · refine ⟨(z.2 - p.2) / 2, by linarith, ?_⟩
      intro h hh
      have hlow : p.2 < z.2 - h := by linarith [hh.2]
      have hhigh : p.2 < z.2 + h := by linarith [hh.1]
      refine ⟨?_, ?_, ?_⟩
      · intro ha
        have heq := congrArg Prod.snd (hunique _ ha rfl)
        change z.2 + h = p.2 at heq
        linarith
      · intro hb
        have heq := congrArg Prod.snd (hunique _ hb rfl)
        change z.2 - h = p.2 at heq
        linarith
      · constructor
        · rintro ⟨q, hq, hqx, hqy⟩
          rw [hunique q hq hqx] at hqy
          linarith
        · rintro ⟨q, hq, hqx, hqy⟩
          rw [hunique q hq hqx] at hqy
          linarith
    · refine ⟨(p.2 - z.2) / 2, by linarith, ?_⟩
      intro h hh
      have hlow : z.2 - h < p.2 := by linarith [hh.1]
      have hhigh : z.2 + h < p.2 := by linarith [hh.2]
      refine ⟨?_, ?_, iff_of_true ⟨p, hp, hpx, hhigh⟩ ⟨p, hp, hpx, hlow⟩⟩
      · intro ha
        have heq := congrArg Prod.snd (hunique _ ha rfl)
        change z.2 + h = p.2 at heq
        linarith
      · intro hb
        have heq := congrArg Prod.snd (hunique _ hb rfl)
        change z.2 - h = p.2 at heq
        linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h hh
    refine ⟨fun ha ↦ hex ⟨_, ha, rfl⟩, fun hb ↦ hex ⟨_, hb, rfl⟩, ?_⟩
    exact iff_of_false (fun ⟨p, hp, hpx, _⟩ ↦ hex ⟨p, hp, hpx⟩)
      (fun ⟨p, hp, hpx, _⟩ ↦ hex ⟨p, hp, hpx⟩)

private theorem local_vertical_crossing {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hsimple : IsSimplePolygon v) (i : Fin n) {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (v i) (v (finRotate n i))) (hreg : ∀ k, z.1 ≠ (v k).1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo 0 ε,
      ((z.1, z.2 + h) ∈ (⋃ j, edge v j)ᶜ ∧ ∀ k, z.1 ≠ (v k).1) ∧
      ((z.1, z.2 - h) ∈ (⋃ j, edge v j)ᶜ ∧ ∀ k, z.1 ≠ (v k).1) ∧
      verticalRayParity (edge v) (z.1, z.2 + h) ≠
        verticalRayParity (edge v) (z.1, z.2 - h) := by
  classical
  have : Nonempty (Fin n) := ⟨i⟩
  have heps : ∀ j : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo 0 ε, j ≠ i →
      (z.1, z.2 + h) ∉ edge v j ∧ (z.1, z.2 - h) ∉ edge v j ∧
      ((∃ p ∈ edge v j, p.1 = z.1 ∧ z.2 + h < p.2) ↔
        (∃ p ∈ edge v j, p.1 = z.1 ∧ z.2 - h < p.2)) := by
    intro j
    by_cases hji : j = i
    · exact ⟨1, zero_lt_one, fun _ _ hj ↦ (hj hji).elim⟩
    · obtain ⟨ε, hε, hprop⟩ := other_edge_vertical_stable hreg
        (interior_edge_not_other hsimple hz hreg (Ne.symm hji))
      exact ⟨ε, hε, fun h hh _ ↦ hprop h hh⟩
  choose ε hε hprop using heps
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  refine ⟨ε j, hε j, ?_⟩
  intro h hh
  have hbound : ∀ k, h ∈ Set.Ioo 0 (ε k) := fun k ↦
    ⟨hh.1, hh.2.trans_le (hj k (Finset.mem_univ k))⟩
  have hzi : z ∈ edge v i := openSegment_subset_segment _ _ _ hz
  have hsame : ∀ p ∈ edge v i, p.1 = z.1 → p = z := by
    intro p hp hpx
    exact segment_vertical_unique (hpx ▸ hreg i) hp hzi hpx
  have ha : (z.1, z.2 + h) ∉ edge v i := by
    intro hmem
    have heq := congrArg Prod.snd (hsame _ hmem rfl)
    change z.2 + h = z.2 at heq
    linarith [hh.1]
  have hb : (z.1, z.2 - h) ∉ edge v i := by
    intro hmem
    have heq := congrArg Prod.snd (hsame _ hmem rfl)
    change z.2 - h = z.2 at heq
    linarith [hh.1]
  refine ⟨⟨?_, hreg⟩, ⟨?_, hreg⟩, ?_⟩
  · rw [Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨k, hk⟩
    by_cases hki : k = i
    · exact ha (hki ▸ hk)
    · exact (hprop k h (hbound k) hki).1 hk
  · rw [Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨k, hk⟩
    by_cases hki : k = i
    · exact hb (hki ▸ hk)
    · exact (hprop k h (hbound k) hki).2.1 hk
  · apply parity_ne_of_one_crossing (i := i)
    · rintro ⟨p, hp, hpx, hpy⟩
      rw [hsame p hp hpx] at hpy
      change z.2 + h < z.2 at hpy
      linarith [hh.1]
    · exact ⟨z, hzi, rfl, by change z.2 - h < z.2; linarith [hh.1]⟩
    · intro k hki
      exact (hprop k h (hbound k) hki).2.2

private theorem exists_nonvertical_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hsimple : IsSimplePolygon v) : ∃ i, (v i).1 ≠ (v (finRotate n i)).1 := by
  classical
  have hn := hsimple.1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra h
  simp only [not_exists, not_not] at h
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (v i).2)
    Finset.univ_nonempty
  let j := (finRotate n).symm i
  have hji : finRotate n j = i := (finRotate n).apply_symm_apply i
  have hne : j ≠ i := by
    intro heq
    exact hsimple.2.1 j (congrArg v (heq.trans hji.symm))
  have hxj : (v j).1 = (v i).1 := (h j).trans (congrArg (fun k ↦ (v k).1) hji)
  have hxk : (v (finRotate n i)).1 = (v i).1 := (h i).symm
  have hjpair : ((v i).1, (v j).2) = v j := Prod.ext hxj.symm rfl
  have hkpair : ((v i).1, (v (finRotate n i)).2) = v (finRotate n i) :=
    Prod.ext hxk.symm rfl
  have hyj : (v j).2 < (v i).2 := by
    refine lt_of_le_of_ne (hmax j (Finset.mem_univ j)) ?_
    intro heq
    exact hsimple.2.1 j ((Prod.ext hxj heq).trans (congrArg v hji.symm))
  have hyk : (v (finRotate n i)).2 < (v i).2 := by
    refine lt_of_le_of_ne (hmax _ (Finset.mem_univ _)) ?_
    intro heq
    exact hsimple.2.1 i (Prod.ext hxk heq).symm
  have hinter := (hsimple.2.2 j i hne).1 hji.symm
  rcases le_total (v j).2 (v (finRotate n i)).2 with hle | hle
  · have hmem : v (finRotate n i) ∈ edge v j := by
      rw [edge, hji]
      have hy : (v (finRotate n i)).2 ∈ segment ℝ (v j).2 (v i).2 := by
        rw [segment_eq_Icc hyj.le]
        exact ⟨hle, hyk.le⟩
      have hm := Set.mem_image_of_mem (fun y : ℝ ↦ ((v i).1, y)) hy
      rw [Prod.image_mk_segment_right] at hm
      simpa only [hjpair, hkpair, Prod.eta] using hm
    have hi : v (finRotate n i) ∈ edge v i := right_mem_segment _ _ _
    have heq : v (finRotate n i) = v i := Set.mem_singleton_iff.mp
      (hinter ▸ (⟨hmem, hi⟩ : v (finRotate n i) ∈ edge v j ∩ edge v i))
    exact hsimple.2.1 i heq.symm
  · have hmem : v j ∈ edge v i := by
      rw [edge, segment_symm]
      have hy : (v j).2 ∈ segment ℝ (v (finRotate n i)).2 (v i).2 := by
        rw [segment_eq_Icc hyk.le]
        exact ⟨hle, hyj.le⟩
      have hm := Set.mem_image_of_mem (fun y : ℝ ↦ ((v i).1, y)) hy
      rw [Prod.image_mk_segment_right] at hm
      simpa only [hjpair, hkpair, Prod.eta] using hm
    have hj : v j ∈ edge v j := left_mem_segment _ _ _
    have heq : v j = v i := Set.mem_singleton_iff.mp
      (hinter ▸ (⟨hj, hmem⟩ : v j ∈ edge v j ∩ edge v i))
    exact hsimple.2.1 j (heq.trans (congrArg v hji.symm))

private theorem exists_regular_interior {n : ℕ} {v : Fin n → ℝ × ℝ} (i : Fin n)
    (hi : (v i).1 ≠ (v (finRotate n i)).1) :
    ∃ z ∈ openSegment ℝ (v i) (v (finRotate n i)), ∀ j, z.1 ≠ (v j).1 := by
  classical
  let a := v i
  let b := v (finRotate n i)
  have hab : a.1 ≠ b.1 := hi
  have hinf : (Set.Ioo (min a.1 b.1) (max a.1 b.1)).Infinite :=
    Set.Ioo_infinite (min_lt_max.mpr hab)
  obtain ⟨x, hx, hnot⟩ := hinf.exists_notMem_finite
    (Set.finite_range (fun j ↦ (v j).1))
  let t := (x - a.1) / (b.1 - a.1)
  have ht : 0 < t ∧ t < 1 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hx
      exact ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hlt),
        (div_lt_one (sub_pos.mpr hlt)).mpr (by linarith [hx.2])⟩
    · simp only [min_eq_right hgt.le, max_eq_left hgt.le] at hx
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr hgt),
        (div_lt_one_of_neg (sub_neg.mpr hgt)).mpr (by linarith [hx.1])⟩
  let z := (1 - t) • a + t • b
  have hzx : z.1 = x := by
    change (1 - t) * a.1 + t * b.1 = x
    dsimp [t]
    field_simp [sub_ne_zero.mpr (Ne.symm hab)]
    ring
  refine ⟨z, ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩, ?_⟩
  intro j hj
  exact hnot ⟨j, (hzx.symm.trans hj).symm⟩

/-- A point is *eligible* if it is off the boundary of the simple polygon and its x-coordinate
is different from that of every vertex. Its parity is the parity of the number of cyclic edges
that meet the open upward vertical ray from the point (the ray excludes its starting point).

1. Eligible points in the same connected component of the boundary's complement have equal parity.
2. Let `z` lie in the relative interior of a nonvertical edge and on no vertical line through a
   vertex. For every sufficiently small `h > 0`, the points directly above and below `z` at
   vertical distance `h` are eligible and have opposite parity.
3. There exist two eligible points of opposite parity in distinct connected components of the
   boundary's complement. In particular, the complement has at least two connected components.

Source: J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≥2. -/
public theorem simplePolygon_verticalRayParity_separation {n : ℕ}
    {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    let exterior := (⋃ i, edge v i)ᶜ
    let regular := fun q : ℝ × ℝ ↦ ∀ j, q.1 ≠ (v j).1
    let eligible := fun q ↦ q ∈ exterior ∧ regular q
    let parity := verticalRayParity (edge v)
    (∀ p q, eligible p → eligible q → q ∈ connectedComponentIn exterior p → parity p = parity q) ∧
    (∀ i, (v i).1 ≠ (v (finRotate n i)).1 →
      ∀ z ∈ openSegment ℝ (v i) (v (finRotate n i)), regular z →
        ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo 0 ε,
          let above := (z.1, z.2 + h)
          let below := (z.1, z.2 - h)
          eligible above ∧ eligible below ∧ parity above ≠ parity below) ∧
    ∃ p q, eligible p ∧ eligible q ∧ parity p ≠ parity q ∧
      connectedComponentIn exterior p ≠ connectedComponentIn exterior q
    := by
  dsimp only
  have hconst : ∀ p q : ℝ × ℝ,
      (p ∈ (⋃ i, edge v i)ᶜ ∧ ∀ j, p.1 ≠ (v j).1) →
      (q ∈ (⋃ i, edge v i)ᶜ ∧ ∀ j, q.1 ≠ (v j).1) →
      q ∈ connectedComponentIn (⋃ i, edge v i)ᶜ p →
      verticalRayParity (edge v) p = verticalRayParity (edge v) q :=
    fun _ _ hp hq hc ↦ parity_eq_of_crossingSum_eq (crossingSum_component hp hq hc)
  refine ⟨hconst, ?_, ?_⟩
  · intro i _ z hz hreg
    exact local_vertical_crossing hsimple i hz hreg
  · obtain ⟨i, hi⟩ := exists_nonvertical_edge hsimple
    obtain ⟨z, hz, hreg⟩ := exists_regular_interior i hi
    obtain ⟨ε, hε, hlocal⟩ := local_vertical_crossing hsimple i hz hreg
    obtain ⟨hp, hq, hne⟩ := hlocal (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
    refine ⟨(z.1, z.2 + ε / 2), (z.1, z.2 - ε / 2), hp, hq, hne, ?_⟩
    exact connectedComponentIn_ne_of_label_ne
      (eligible := {q : ℝ × ℝ | q ∈ (⋃ j, edge v j)ᶜ ∧ ∀ k, q.1 ≠ (v k).1})
      (label := verticalRayParity (edge v))
      (fun p hp q hq hc ↦ hconst p q hp hq hc) hp hq hq.1 hne

end EuclideanGeometry
