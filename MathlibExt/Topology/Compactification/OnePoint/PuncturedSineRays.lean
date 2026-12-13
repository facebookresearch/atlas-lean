/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.ProductRays
public import Counterexamples.TopologistsSineCurve
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! # An inaccessible point with an accessible square -/

public noncomputable section

open Set Function Filter TopologicalSpace Topology Real TopologistsSineCurve
open scoped OnePoint NNReal

namespace RayAccessibility

local notation "K" => (Set.inter T (Icc ((0, -1) : ℝ × ℝ) (1, 1)))
local notation "D" => (Set.ofPred (fun z : K ↦ Ne (Subtype.val z) ((0, 0) : ℝ × ℝ)))

private lemma bar_connected : IsPathConnected Z :=
  ((convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.mpr (by norm_num))).image
    (continuous_const.prodMk continuous_id)

private lemma barrier : ¬ JoinedIn T w (0, 0) := by
  intro j
  have graph : IsPathConnected S := ((convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi).image' (by
    exact continuousOn_id.prodMk (continuous_sin.comp_continuousOn
      (continuousOn_inv₀.mono fun _ h ↦ h.ne')))
  apply not_isPathConnected_T; refine ⟨w,w_mem_T,?_⟩
  intro z hz; rcases hz with g | b
  · exact (graph.joinedIn w (by exact ⟨1,zero_lt_one,rfl⟩) z g).mono subset_union_left
  · exact j.trans ((bar_connected.joinedIn (0, 0) ⟨0,by norm_num,rfl⟩ z b).mono subset_union_right)

private def tip : K := ⟨(0, 0),zero_mem_T,by norm_num⟩

private def along : C(Ioc (0 : ℝ) 1, D) where
  toFun z := ⟨⟨(z.val,sin z.val⁻¹),Or.inl ⟨z.val,z.prop.1,rfl⟩,
    ⟨z.prop.1.le,neg_one_le_sin _⟩,⟨z.prop.2,sin_le_one _⟩⟩,
    fun h ↦ z.prop.1.ne' (congrArg Prod.fst h)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk (continuous_sin.comp
      (continuous_subtype_val.inv₀ (fun z ↦ z.prop.1.ne')))

private lemma escape_origin (u : ℕ → D) (h : Tendsto (fun n ↦ (u n).val.val) atTop (𝓝 (0, 0))) :
    Tendsto u atTop (cocompact D) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr; intro A hc
  let f (z : D) := z.val.val
  have hh : IsClosed (f '' A) :=
    (hc.image (continuous_subtype_val.comp continuous_subtype_val)).isClosed
  have hn : (0, 0) ∉ f '' A := by rintro ⟨z,_,he⟩; exact z.prop he
  filter_upwards [h.eventually (hh.isOpen_compl.mem_nhds hn)] with n he
  exact fun hA ↦ he ⟨u n,hA,rfl⟩

private lemma intrinsic (x : D) (hx : x.val.val = w) (start : x = along ⟨1, zero_lt_one, le_rfl⟩)
    (jg : ∀ t, Joined x (along t)) : ∃ r : CocompactMap ℝ≥0 (pathComponent x), (r 0).val = x := by
  let first (z : pathComponent x) := z.val.val.val.1
  have notzero (z : pathComponent x) : first z ≠ 0 := by
    intro hz; have ht := z.val.val.prop.1
    have hb : z.val.val.val ∈ Z := by
      rcases ht with ⟨v,hv,he⟩ | h; · exact (hv.ne' ((congrArg Prod.fst he).trans hz)).elim
      exact h
    let inc (a : D) : T := ⟨a.val.val,a.val.prop.1⟩
    have hc : Continuous inc := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have j := (mem_pathComponent_iff.mp z.prop).map hc
    have j' := (joinedIn_iff_joined (x.val.prop.1) (z.val.val.prop.1)).mpr j
    rw [hx] at j'; exact barrier (j'.trans ((bar_connected.joinedIn _ hb _
      ⟨0,by norm_num,rfl⟩).mono subset_union_right))
  let height (t : ℝ≥0) : Ioc (0 : ℝ) 1 := ⟨1 / ((t : ℝ)+1),by positivity,
    (div_le_one (by positivity)).mpr (by linarith [t.prop])⟩
  let f (t : ℝ≥0) : pathComponent x := ⟨along (height t),jg _⟩
  have hc : Continuous f := (along.continuous.comp (show Continuous height by
    dsimp [height]; fun_prop (disch := intro t; positivity))).subtype_mk _
  have lim : Tendsto (fun t : ℝ≥0 ↦ first (f t)) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ≥0 ↦ 1 / ((t : ℝ)+1)) atTop (𝓝 0)
    simpa only [one_div,Function.comp_def,id_eq] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  have esc : Tendsto f atTop (cocompact (pathComponent x)) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr; intro A hA
    have c : Continuous first := by dsimp [first]; fun_prop
    have h0 : (0 : ℝ) ∉ first '' A := by rintro ⟨z,_,he⟩; exact notzero z he
    filter_upwards [lim.eventually ((hA.image c).isClosed.isOpen_compl.mem_nhds h0)] with t ht
    exact fun hm ↦ ht ⟨f t,hm,rfl⟩
  refine ⟨⟨⟨f,hc⟩,by change Tendsto f _ _; rwa [cocompact_eq_atTop]⟩,?_⟩
  change along (height 0) = x; rw [start]; congr 1; apply Subtype.ext; norm_num [height]

/-- **A punctured sine curve gains a path to infinity in its square.**

Truncate the closed topologist's sine curve to $0\le x\le1$, retaining the full vertical
limit segment, then delete only $(0, 0)$ to form $D$. This locally compact metric space
contains the graph point $w=(1,\sin 1)$. Its path component contains a sequence escaping
every compact subset of $D$, and even has a ray from $w$ proper in that component. Yet $w$
is not joined to infinity in $D^*$. Nevertheless
$(w,w)$ is joined to infinity in the one-point compactification of $D\times D$.

Source: Puncture and product example derived here in connection with O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov, *Elementary Topology: Problem Textbook*, §14′7, 14.N/P,
p. 79, which uses the positive oscillating graph with just the origin adjoined, not the
full limit segment or this product. -/
theorem punctured_square : LocallyCompactSpace D ∧ ∃ x : D, x.val.val = w ∧
    (∃ u : ℕ → D, (∀ n, Joined x (u n)) ∧ Tendsto u atTop (cocompact D)) ∧
    (∃ r : CocompactMap ℝ≥0 (pathComponent x), (r 0).val = x) ∧
    ¬ Joined (x : OnePoint D) ∞ ∧ Joined ((x,x) : OnePoint (D × D)) ∞ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_left isClosed_T)
  have op : IsOpen D := isOpen_ne_fun continuous_subtype_val continuous_const
  refine ⟨op.isOpenEmbedding_subtypeVal.locallyCompactSpace,?_⟩
  let x := along ⟨1, zero_lt_one, le_rfl⟩
  have hx : x.val.val = w := rfl
  have no : ¬ Joined (x : OnePoint D) ∞ := by
    let e := OnePoint.equivOfIsEmbeddingOfRangeEq tip (Subtype.val : D → K) IsEmbedding.subtypeVal
      (by rw [Subtype.range_val]; ext z; change (z.val ≠ tip.val) ↔ z ≠ tip
          exact not_congr Subtype.ext_iff.symm)
    intro h; have j := h.map e.continuous
    change Joined x.val tip at j
    apply barrier
    have k := j.map (f := fun z : K ↦ (⟨z.val,z.prop.1⟩ : T)) (continuous_subtype_val.subtype_mk _)
    exact (joinedIn_iff_joined w_mem_T zero_mem_T).mpr k
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((xSeq_tendsto 0).eventually (gt_mem_nhds zero_lt_one))
  let z (n : ℕ) : Ioc (0 : ℝ) 1 := ⟨xSeq 0 (n+N),xSeq_pos _ _,(hN _ (by omega)).le⟩
  let u n := along (z n)
  have jg (t : Ioc (0 : ℝ) 1) : Joined x (along t) := by
    have : PathConnectedSpace (Ioc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.mpr zero_lt_one))
    exact (PathConnectedSpace.joined _ _).map along.continuous
  have jp (n : ℕ) : Joined x (u n) := jg (z n)
  have eu : Tendsto u atTop (cocompact D) := by
    apply escape_origin; apply Filter.Tendsto.prodMk_nhds
    · exact (xSeq_tendsto 0).comp (tendsto_add_atTop_nat N)
    · apply tendsto_const_nhds.congr; intro n
      exact (sin_inv_xSeq (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (n+N)).symm
  exact ⟨x,hx,⟨u,jp,eu⟩,intrinsic x hx rfl jg,no,(joined_infty_iff _).mpr (staircase jp jp eu eu)⟩

end RayAccessibility
