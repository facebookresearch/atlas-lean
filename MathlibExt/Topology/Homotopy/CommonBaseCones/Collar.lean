/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CommonBaseCones.Book

/-! # The reference cone together with open collars in the other pages -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopCat Topology Set Function
open scoped unitInterval
namespace CommonBaseCones
variable (X : TopCat.{0}) (d : ℕ)

@[expose] def core : Set (book X d) := {p | ∀ i, p.1.2 i < 2 / 3}
@[expose] def caps : Set (book X d) := {p | ∃ i, 1 / 3 < p.1.2 i}
private lemma coord_cont (i : Fin d) : Continuous (fun p : book X d => p.1.2 i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
lemma core_open : IsOpen (core X d) := by
  rw [core, Set.ofPred_forall]; exact isOpen_iInter_of_finite
    (fun i => isOpen_lt (coord_cont X d i) continuous_const)
lemma caps_open : IsOpen (caps X d) := by
  rw [caps, Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_lt continuous_const (coord_cont X d i)
lemma cover : (univ : Set (book X d)) ⊆ interior (core X d) ∪ interior (caps X d) := by
  rw [(core_open X d).interior_eq, (caps_open X d).interior_eq]
  intro p _; by_cases h : ∀ i, p.1.2 i < 2 / 3
  · exact Or.inl h
  · push Not at h; obtain ⟨i, hi⟩ := h; exact Or.inr ⟨i, lt_of_lt_of_le (by norm_num) hi⟩
lemma ref_core (z : cone X) : page X d none z ∈ core X d := fun i => by
  change (0 : ℝ) < 2 / 3; norm_num
lemma some_core_iff (i : Fin d) (z : cone X) : page X d (some i) z ∈ core X d ↔
    height X z < 2 / 3 := by
  constructor
  · intro h; simpa [page, tag] using h i
  · intro h j; change (if some i = some j then height X z else 0) < _
    split_ifs <;> first | exact h | norm_num

private def shift [Nonempty X] (p : unitInterval × coneLowerSet X) : cone X :=
  let q := ((coneLowerCylinderHomeomorph X).symm p.2).1
  coneCylinder X (q.1, TopCat.I.homeomorph.symm (unitInterval.symm p.1 * TopCat.I.homeomorph q.2))
private lemma cont_shift [Nonempty X] : Continuous (shift X) := by
  let f : coneLowerSet X → X × TopCat.I := fun z => ((coneLowerCylinderHomeomorph X).symm z).1
  have hf : Continuous f :=
    continuous_subtype_val.comp (coneLowerCylinderHomeomorph X).symm.continuous
  apply (coneCylinder X).hom.continuous.comp
  change Continuous (fun p : unitInterval × coneLowerSet X => ((f p.2).1,
    TopCat.I.homeomorph.symm (unitInterval.symm p.1 * TopCat.I.homeomorph (f p.2).2)))
  apply Continuous.prodMk (hf.fst.comp continuous_snd)
  apply TopCat.I.homeomorph.symm.continuous.comp
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).mul
    (continuous_subtype_val.comp (TopCat.I.homeomorph.continuous.comp (hf.snd.comp continuous_snd)))
private lemma lower_repr [Nonempty X] (z : coneLowerSet X) :
    coneCylinder X (((coneLowerCylinderHomeomorph X).symm z).1) = z.1 := by
  simpa only [coneLowerCylinderHomeomorph_apply] using
    congrArg Subtype.val ((coneLowerCylinderHomeomorph X).apply_symm_apply z)
private lemma lower_height [Nonempty X] (z : coneLowerSet X) :
    (((coneLowerCylinderHomeomorph X).symm z).1).2 = coneHeight X z.val := by
  rw [← lower_repr X z, coneHeight_coneCylinder_apply]
private lemma height_shift [Nonempty X] (t : unitInterval) (z : coneLowerSet X) :
    height X (shift X (t, z)) = (1-t.val) * height X z.1 := by
  simp only [height, shift, coneHeight_coneCylinder_apply, Homeomorph.apply_symm_apply]
  rw [lower_height]; rfl
private lemma shift_zero [Nonempty X] (z : coneLowerSet X) : shift X (0, z) = z.1 := by
  simpa [shift, unitInterval.symm_zero] using lower_repr X z
private lemma shift_seam [Nonempty X] (t : unitInterval) (z : coneLowerSet X)
    (hz : height X z.1 = 0) : shift X (t, z) = z.1 := by
  have ht : TopCat.I.homeomorph (((coneLowerCylinderHomeomorph X).symm z).1).2 = 0 := by
    apply Subtype.ext; rw [lower_height]; exact hz
  let q := ((coneLowerCylinderHomeomorph X).symm z).1
  change coneCylinder X (q.1, TopCat.I.homeomorph.symm (unitInterval.symm t * _)) = _
  have he : unitInterval.symm t * TopCat.I.homeomorph q.2 = TopCat.I.homeomorph q.2 := by
    rw [ht, mul_zero]
  rw [he, Homeomorph.symm_apply_apply]; exact lower_repr X z

open Classical in
private def moved [Nonempty X] (p : unitInterval × core X d) : cone X :=
  if p.2.1.1.2 = 0 then p.2.1.1.1 else if h : p.2.1.1.1 ∈ coneLowerSet X then
    shift X (p.1, ⟨_, h⟩) else p.2.1.1.1
private def locus (j : Option (Fin d)) : Set (unitInterval × core X d) :=
  (fun p => p.2.val) ⁻¹' range (page X d j)
private lemma locus_closed (j : Option (Fin d)) : IsClosed (locus X d j) :=
  (closed_page X d j).preimage (continuous_subtype_val.comp continuous_snd)
private lemma locus_cov : ⋃ j, locus X d j = univ := eq_univ_of_forall fun p =>
  mem_iUnion.mpr (page_surj X d p.2.val)
private lemma locus_tag {p : unitInterval × core X d} {j} (h : p ∈ locus X d j) :
    p.2.val.1.2 = tag d j (height X p.2.val.1.1) := by
  obtain ⟨w, hw⟩ := h; change page X d j w = p.2.val at hw; rw [← hw]; rfl
private lemma at_some {p : unitInterval × core X d} {i} (h : p ∈ locus X d (some i)) :
    p.2.val.1.1 ∈ coneLowerSet X := by
  obtain ⟨w, hw⟩ := h; change page X d (some i) w = p.2.val at hw
  have hU := p.2.property; rw [← hw] at hU ⊢
  exact (some_core_iff X d i w).mp hU
private lemma moved_none [Nonempty X] {p : unitInterval × core X d}
    (h : p ∈ locus X d none) : moved X d p = p.2.1.1.1 := by
  have ht : p.2.1.1.2 = 0 := locus_tag X d h
  simp [moved, ht]
private lemma moved_some [Nonempty X] {p : unitInterval × core X d} {i}
    (h : p ∈ locus X d (some i)) :
    moved X d p = shift X (p.1, ⟨_, at_some X d h⟩) := by
  unfold moved; rw [dite_eq_left (at_some X d h)]; split_ifs with e
  · apply (shift_seam X p.1 ⟨_, at_some X d h⟩ _).symm
    have eq := congrFun ((locus_tag X d h).symm.trans e) i
    simpa [tag] using eq
  · rfl
private lemma moved_cont [Nonempty X] : Continuous (moved X d) := by
  apply (locallyFinite_of_finite (locus X d)).continuous (locus_cov X d) (locus_closed X d)
  intro j; rw [continuousOn_iff_continuous_domRestrict]; cases j with
  | none =>
    exact (show Continuous (fun p : locus X d none => p.val.2.val.1.1) by fun_prop).congr
      (fun p => (moved_none X d p.property).symm)
  | some i =>
    exact ((cont_shift X).comp (show Continuous (fun p : locus X d (some i) =>
      (p.val.1, (⟨_, at_some X d p.property⟩ : coneLowerSet X))) by fun_prop)).congr
      (fun p => (moved_some X d p.property).symm)

private def during [Nonempty X] (p : unitInterval × core X d) : core X d := by
  let q := fun i => (1 - p.1.val) * p.2.val.1.2 i
  refine ⟨⟨(moved X d p, q), ?_⟩, ?_⟩
  · obtain ⟨j, z, hz⟩ := page_surj X d p.2.val
    have h : p ∈ locus X d j := ⟨z, hz⟩
    refine ⟨j, ?_⟩; funext i; change (1-_) * p.2.val.1.2 i = _
    rw [locus_tag X d h]; cases j with
    | none => simp [tag]
    | some j => rw [moved_some X d h, height_shift]; simp [tag]
  · intro i; change (1 - p.1.val) * p.2.val.1.2 i < _
    have h := p.2.property i
    nlinarith [p.1.2.1, p.1.2.2, mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr h.le)]

private lemma during_cont [Nonempty X] : Continuous (during X d) := by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply Continuous.prodMk
  · exact moved_cont X d
  · apply continuous_pi; intro i; fun_prop

private def refMap : C(cone X, core X d) :=
  ⟨fun z => ⟨page X d none z, ref_core X d z⟩, (page X d none).continuous.subtype_mk _⟩

/-- **A reference cone and short collars of all the other cones form a contractible region.**
Glue $d+1$ cones on a nonempty $X$ along their height-zero bases, with distinct height-one
apices. Keep a reference cone in full and take the points of height less than $2/3$ in every
other cone. This open region is contractible, even if $X$ is disconnected. Short collars
shrink to the common base while the reference cone stays fixed; the reference cone then
contracts to its apex.

Source: Derived here for the finite-cone problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 20, p. 132. -/
lemma core_contractible [Nonempty X] : ContractibleSpace (core X d) := by
  rw [contractible_iff_id_nullhomotopic]
  let endMap : C(core X d, cone X) := ⟨fun z => moved X d (1, z),
    (moved_cont X d).comp (continuous_const.prodMk continuous_id)⟩
  let H : (ContinuousMap.id (core X d)).Homotopy ((refMap X d).comp endMap) :=
    { toFun := during X d
      continuous_toFun := during_cont X d
      map_zero_left := fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · change moved X d (0, z) = _; unfold moved; split_ifs <;> first | rfl | apply shift_zero
        · funext i; change (1 - (0:unitInterval).val) * _ = _; simp
      map_one_left := fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · funext i; change (1 - (1:unitInterval).val) * _ = _; simp [tag, refMap, page] }
  let C : (ContinuousMap.id (cone X)).Homotopy (ContinuousMap.const _ (conePoint X PUnit.unit)) :=
    coneContractingHomotopy X
  let F := C.comp (ContinuousMap.Homotopy.refl endMap)
  exact ⟨refMap X d (conePoint X PUnit.unit), ⟨H.trans ((ContinuousMap.Homotopy.refl
    (refMap X d)).comp F)⟩⟩

end CommonBaseCones
