/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.Suspension
public import Mathlib.Topology.LocallyFinite

/-! # A finite family of cones with the same base and separate apices -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Topology Set Function TopCat
open scoped unitInterval
namespace CommonBaseCones

variable (X : TopCat.{0}) (d : ℕ)

@[expose] def height (z : cone X) : ℝ := (TopCat.I.homeomorph (coneHeight X z) : unitInterval)
lemma height_cont : Continuous (height X) :=
  continuous_subtype_val.comp (TopCat.I.homeomorph.continuous.comp (coneHeight X).hom.continuous)
lemma height_base (x : X) : height X (coneBase X x) = 0 := by
  simp [height, coneHeight_coneBase_apply]
lemma height_apex : height X (conePoint X PUnit.unit) = 1 := by
  unfold height; rw [show coneHeight X (conePoint X PUnit.unit) = 1 from
    ConcreteCategory.congr_hom (conePoint_coneHeight X) PUnit.unit]; norm_num
lemma base_of_height_zero (z : cone X) (h : height X z = 0) : ∃ x, coneBase X x = z := by
  apply coneHeight_eq_zero_exists_base
  apply TopCat.I.homeomorph.injective; apply Subtype.ext; simpa [height] using h

@[expose] def tag (j : Option (Fin d)) (r : ℝ) (i : Fin d) : ℝ := if j = some i then r else 0
lemma tag_cont (j : Option (Fin d)) : Continuous (tag d j) := continuous_pi fun _ =>
  continuous_if_const _ (fun _ => continuous_id) (fun _ => continuous_const)
private lemma tag_eq {j k : Option (Fin d)} {r : ℝ} (h : tag d j r = tag d k r) :
    j = k ∨ r = 0 := by
  by_cases e : j = k; · exact Or.inl e
  right; cases j with
  | none => cases k with
    | none => contradiction
    | some i => simpa [tag] using (congrFun h i).symm
  | some i => simpa [tag, Ne.symm e] using congrFun h i

/-- **A finite book of cones glued along their common base.**
Take one reference cone on a space $X$ and another $d$ cones on the same space. Identify
equal base points on all pages, and make no other identifications. A point is recorded by
its position in the standard cone and $d$ real coordinates: all zero on the reference page,
or its height in the coordinate of its page and zero elsewhere. Give this union the subspace
topology. A function out of it is continuous exactly when it is continuous on every page.

Source: This model is derived for the finite family of cones in the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Exercise 20, p. 132. -/
@[expose] def book : Type := {p : cone X × (Fin d → ℝ) // ∃ j : Option (Fin d),
  p.2 = fun i => if j = some i then height X p.1 else 0}
instance : TopologicalSpace (book X d) := instTopologicalSpaceSubtype

@[expose] def page (j : Option (Fin d)) : C(cone X, book X d) :=
  ⟨fun z => ⟨(z, tag d j (height X z)), j, rfl⟩,
    (continuous_id.prodMk ((tag_cont d j).comp (height_cont X))).subtype_mk _⟩

lemma page_surj (p : book X d) : ∃ j z, page X d j z = p := by
  obtain ⟨j, h⟩ := p.2
  exact ⟨j, p.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩

lemma page_eq_iff (j k : Option (Fin d)) (z w : cone X) :
    page X d j z = page X d k w ↔ z = w ∧ (j = k ∨ ∃ x, coneBase X x = z) := by
  constructor
  · intro h; obtain rfl : z = w := congrArg (fun p => p.1.1) h
    refine ⟨rfl, (tag_eq d (congrArg (fun p => p.1.2) h)).imp_right (base_of_height_zero X z)⟩
  · rintro ⟨rfl, rfl | ⟨x, rfl⟩⟩; · rfl
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · rfl
    · funext i; simp [page, tag, height_base]

private lemma range_page (j : Option (Fin d)) : range (page X d j) =
    {p | p.1.2 = tag d j (height X p.1.1)} := by
  ext p; constructor
  · rintro ⟨x, rfl⟩; rfl
  · exact fun h => ⟨p.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩

lemma closed_page (j : Option (Fin d)) : IsClosed (range (page X d j)) := by
  rw [range_page]; exact isClosed_eq (continuous_snd.comp continuous_subtype_val)
    ((tag_cont d j).comp ((height_cont X).comp (continuous_fst.comp continuous_subtype_val)))

lemma continuous_iff_pages {Y : Type*} [TopologicalSpace Y] (f : book X d → Y) :
    Continuous f ↔ ∀ j, Continuous (f ∘ page X d j) := by
  constructor
  · exact fun h j => h.comp (page X d j).continuous
  intro h; apply (locallyFinite_of_finite (fun j => range (page X d j))).continuous
  · exact eq_univ_of_forall fun p => mem_iUnion.mpr (page_surj X d p)
  · exact closed_page X d
  · intro j
    apply (((h j).comp (continuous_fst.comp continuous_subtype_val)).continuousOn).congr
    rintro _ ⟨z, rfl⟩; rfl

lemma cone_contractible [Nonempty X] : ContractibleSpace (cone X) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨conePoint X PUnit.unit, ⟨coneContractingHomotopy X⟩⟩

lemma pathConnected [Nonempty X] : PathConnectedSpace (book X d) := by
  let x : X := Classical.choice inferInstance
  have := cone_contractible X
  refine { nonempty := ⟨page X d none (coneBase X x)⟩, joined := ?_ }
  intro p q
  obtain ⟨j, z, rfl⟩ := page_surj X d p; obtain ⟨k, w, rfl⟩ := page_surj X d q
  have e := (page_eq_iff X d j k (coneBase X x) (coneBase X x)).mpr ⟨rfl, Or.inr ⟨x, rfl⟩⟩
  have a := (PathConnectedSpace.joined z (coneBase X x)).map (page X d j).continuous
  rw [e] at a
  exact a.trans ((PathConnectedSpace.joined (coneBase X x) w).map (page X d k).continuous)

/-- **Over an empty base the cone apices remain separate.**
Use the cone convention which adjoins an apex even to the empty space. Gluing $d+1$ such cones
along the empty base gives a discrete space with $d+1$ points, not the empty space.

Source: Derived here for the empty-base case of the common-base construction posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Exercise 20, p. 132. -/
def emptyBase [IsEmpty X] : Fin (d + 1) ≃ₜ book X d := by
  let f (j : Option (Fin d)) := page X d j (conePoint X PUnit.unit)
  have hi : Injective f := by
    intro i j h; rcases ((page_eq_iff X d _ _ _ _).mp h).2 with h | ⟨x, _⟩
    · exact h
    · exact isEmptyElim x
  have hs : Surjective f := by
    intro p; obtain ⟨j, z, rfl⟩ := page_surj X d p; exact ⟨j, congrArg (page X d j)
      (cone_eq_conePoint_of_isEmpty X z).symm⟩
  let labels : Fin (d + 1) ≃ Option (Fin d) := Fintype.equivOfCardEq (by simp)
  let e := labels.trans (Equiv.ofBijective f ⟨hi, hs⟩)
  refine ⟨e, continuous_of_discreteTopology, (continuous_iff_pages X d e.symm).mpr ?_⟩
  intro j; apply (continuous_const (y := e.symm (f j))).congr; intro z
  change e.symm (f j) = e.symm (page X d j z)
  rw [cone_eq_conePoint_of_isEmpty X z]

end CommonBaseCones
