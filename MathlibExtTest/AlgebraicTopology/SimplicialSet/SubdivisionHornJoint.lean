/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # The joint of the two standard charts in the subdivided inner two-horn -/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Finset
open scoped Simplicial

namespace MathlibExtTest.SubdivisionHornJoint

abbrev Vertex (n : ℕ) := ULift.{0} (Fin (n + 1))
abbrev Chain (n : ℕ) := PartialOrder.NonemptyFiniteChains (Vertex n)

abbrev leftSupport : Finset (Vertex 2) := {⟨0⟩, ⟨1⟩}
abbrev rightSupport : Finset (Vertex 2) := {⟨1⟩, ⟨2⟩}
abbrev Support := {s : Finset (Vertex 2) // s.Nonempty ∧ (s ⊆ leftSupport ∨ s ⊆ rightSupport)}

abbrev jointSupport : Support :=
  ⟨{⟨1⟩}, by decide, Or.inl (by decide)⟩

noncomputable abbrev ordinalFaces : SimplexCategory ⥤ PartOrd.{0} :=
  SimplexCategory.toPartOrd ⋙ PartOrd.nonemptyFiniteChainsFunctor

abbrev leftVertex (x : Vertex 1) : Vertex 2 := ULift.up ((2 : Fin 3).succAbove x.down)
abbrev rightVertex (x : Vertex 1) : Vertex 2 := ULift.up ((0 : Fin 3).succAbove x.down)

/-- Include the supports of one edge using its original vertex inclusion. -/
def edgeSupports (f : Vertex 1 → Vertex 2)
    (valid : (∀ x, f x ∈ leftSupport) ∨ (∀ x, f x ∈ rightSupport)) :
    ordinalFaces.obj ⦋1⦌ ⟶ PartOrd.of Support :=
  PartOrd.ofHom
    { toFun := fun s => ⟨s.finset.image f, s.nonempty.image f, by
        have image_subset (A : Finset (Vertex 2)) (hA : ∀ x, f x ∈ A) :
            s.finset.image f ⊆ A := by
          intro v hv
          obtain ⟨u, _, rfl⟩ := mem_image.mp hv
          exact hA u
        exact valid.imp (image_subset leftSupport) (image_subset rightSupport)⟩
      monotone' := fun _ _ h => image_subset_image h }

noncomputable abbrev leftFaces : ordinalFaces.obj ⦋1⦌ ⟶ PartOrd.of Support :=
  edgeSupports leftVertex (Or.inl (by decide))

noncomputable abbrev rightFaces : ordinalFaces.obj ⦋1⦌ ⟶ PartOrd.of Support :=
  edgeSupports rightVertex (Or.inr (by decide))

noncomputable abbrev jointFaces : ordinalFaces.obj ⦋0⦌ ⟶ PartOrd.of Support :=
  PartOrd.ofHom ⟨fun _ => jointSupport, fun _ _ _ => le_rfl⟩

abbrev leftEndpoint : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) (0 : Fin 2)
abbrev rightEndpoint : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) (1 : Fin 2)

private theorem local_support (i : Fin 2) (s : Chain 0) :
    ((ordinalFaces.map (SimplexCategory.δ (n := 0) i)) s : Chain 1).finset =
      {ULift.up (i.succAbove 0)} := by
  obtain ⟨q, hq⟩ := s.nonempty
  have vertex_zero (x : Vertex 0) : x = ULift.up (0 : Fin 1) := by
    have hx := x.down.isLt
    exact ULift.ext (Fin.ext (by omega))
  let inclusion : Vertex 0 →o Vertex 1 :=
    (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ (n := 0) i)).hom
  have map_chain : ((ordinalFaces.map (SimplexCategory.δ (n := 0) i)) s : Chain 1) =
      s.map inclusion := rfl
  have image_zero : inclusion (ULift.up (0 : Fin 1)) = ULift.up (i.succAbove 0) := rfl
  calc
    _ = (s.map inclusion).finset :=
      congrArg (fun mapped : Chain 1 => mapped.finset) map_chain
    _ = _ := by
      ext y
      change y ∈ (s.map inclusion).finset ↔
        y ∈ ({ULift.up (i.succAbove 0)} : Finset (Vertex 1))
      refine (PartialOrder.NonemptyFiniteChains.mem_map_iff s inclusion y).trans ?_
      constructor
      · rintro ⟨x, _, hy⟩
        exact Finset.mem_singleton.mpr
          (hy.symm.trans ((congrArg inclusion (vertex_zero x)).trans image_zero))
      · intro hy
        have hy' := Finset.mem_singleton.mp hy
        exact ⟨q, hq, ((congrArg inclusion (vertex_zero q)).trans image_zero).trans hy'.symm⟩

private theorem left_joint : ordinalFaces.map leftEndpoint ≫ leftFaces = jointFaces := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext s
  apply Subtype.ext
  have hs : ((ordinalFaces.map leftEndpoint) s : Chain 1).finset =
      ({ULift.up (1 : Fin 2)} : Finset (Vertex 1)) := local_support 0 (show Chain 0 from s)
  change Finset.image leftVertex ((ordinalFaces.map leftEndpoint) s : Chain 1).finset = {⟨1⟩}
  exact (congrArg (fun t : Finset (Vertex 1) => t.image leftVertex) hs).trans (by decide)

private theorem right_joint : ordinalFaces.map rightEndpoint ≫ rightFaces = jointFaces := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext s
  apply Subtype.ext
  have hs : ((ordinalFaces.map rightEndpoint) s : Chain 1).finset =
      ({ULift.up (0 : Fin 2)} : Finset (Vertex 1)) := local_support 1 (show Chain 0 from s)
  change Finset.image rightVertex ((ordinalFaces.map rightEndpoint) s : Chain 1).finset = {⟨1⟩}
  exact (congrArg (fun t : Finset (Vertex 1) => t.image rightVertex) hs).trans (by decide)

noncomputable abbrev standardChart (n : ℕ) :
    SSet.sd.obj (Δ[n] : SSet.{0}) ⟶ PartOrd.nerveFunctor.obj (ordinalFaces.obj ⦋n⦌) :=
  (SSet.stdSimplex.sdIso.app ⦋n⦌).hom

noncomputable abbrev leftLeg : SSet.sd.obj (Δ[1] : SSet.{0}) ⟶ nerve Support :=
  standardChart 1 ≫ PartOrd.nerveFunctor.map leftFaces

noncomputable abbrev rightLeg : SSet.sd.obj (Δ[1] : SSet.{0}) ⟶ nerve Support :=
  standardChart 1 ≫ PartOrd.nerveFunctor.map rightFaces

noncomputable abbrev jointLeg : SSet.sd.obj (Δ[0] : SSet.{0}) ⟶ nerve Support :=
  standardChart 0 ≫ PartOrd.nerveFunctor.map jointFaces

private theorem transport (i : Fin 2) (leg : ordinalFaces.obj ⦋1⦌ ⟶ PartOrd.of Support)
    (h : ordinalFaces.map (SimplexCategory.δ (n := 0) i) ≫ leg = jointFaces) :
    SSet.sd.map (SSet.stdSimplex.δ i) ≫ (standardChart 1 ≫ PartOrd.nerveFunctor.map leg) =
      jointLeg := by
  have hn := (SSet.stdSimplex.sdIso.{0}).hom.naturality (SimplexCategory.δ (n := 0) i)
  change SSet.sd.map (SSet.stdSimplex.δ i) ≫ standardChart 1 =
    standardChart 0 ≫ PartOrd.nerveFunctor.map (ordinalFaces.map (SimplexCategory.δ (n := 0) i))
    at hn
  change _ = standardChart 0 ≫ PartOrd.nerveFunctor.map jointFaces
  rw [← Category.assoc, hn, Category.assoc, ← PartOrd.nerveFunctor.map_comp, h]

/-- The two actual subdivided edge charts meet over global support `{1}`, read as `{1}` on
`01` and `{0}` on `12`. Their common receiving map is the descender of the subdivided pushout. -/
theorem joint_legs :
    (∀ s : Chain 0, ((ordinalFaces.map leftEndpoint) s : Chain 1).finset =
      ({ULift.up (1 : Fin 2)} : Finset (Vertex 1))) ∧
    (∀ s : Chain 0, ((ordinalFaces.map rightEndpoint) s : Chain 1).finset =
      ({ULift.up (0 : Fin 2)} : Finset (Vertex 1))) ∧
    ∃ Θ : SSet.sd.obj (Λ[2, 1] : SSet.{0}) ⟶ nerve Support,
      SSet.sd.map SSet.horn₂₁.ι₀₁ ≫ Θ = leftLeg ∧
      SSet.sd.map SSet.horn₂₁.ι₁₂ ≫ Θ = rightLeg ∧
      SSet.sd.map (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁) ≫ Θ = jointLeg ∧
      SSet.sd.map (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₁.ι₁₂) ≫ Θ = jointLeg := by
  have hl := transport 0 leftFaces left_joint
  have hr := transport 1 rightFaces right_joint
  have hp := SSet.sd.map_isPushout SSet.horn₂₁.isPushout.{0}
  let Θ := hp.desc leftLeg rightLeg (hl.trans hr.symm)
  have hL : SSet.sd.map SSet.horn₂₁.ι₀₁ ≫ Θ = leftLeg := hp.inl_desc _ _ _
  have hR : SSet.sd.map SSet.horn₂₁.ι₁₂ ≫ Θ = rightLeg := hp.inr_desc _ _ _
  refine ⟨local_support 0, local_support 1, Θ, hL, hR, ?_, ?_⟩
  · rw [SSet.sd.map_comp, Category.assoc, hL]
    exact hl
  · rw [SSet.sd.map_comp, Category.assoc, hR]
    exact hr

private def pullSupport (f : Vertex 1 → Vertex 2) (s : Support)
    (hs : s.val ⊆ (Finset.univ : Finset (Vertex 1)).image f) : Chain 1 where
  finset := Finset.univ.filter fun w => f w ∈ s.val
  nonempty := by
    obtain ⟨v, hv⟩ := s.property.1
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (hs hv)
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, he.symm ▸ hv⟩⟩
  comparable u v := le_total u.val v.val

private theorem pullSupport_image (f : Vertex 1 → Vertex 2) (s : Support)
    (hs : s.val ⊆ (Finset.univ : Finset (Vertex 1)).image f) :
    (pullSupport f s hs).finset.image f = s.val := by
  ext v
  change v ∈ ((Finset.univ.filter fun w => f w ∈ s.val).image f) ↔ v ∈ s.val
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (hs hv)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, he.symm ▸ hv⟩, he⟩

private theorem branch_image {d : SimplexCategoryᵒᵖ} (flag : (nerve Support).obj d)
    (f : Vertex 1 → Vertex 2)
    (valid : (∀ x, f x ∈ leftSupport) ∨ (∀ x, f x ∈ rightSupport))
    (lastInBranch : (flag.obj (Fin.last d.unop.len)).val ⊆ Finset.univ.image f) :
    ∃ preimage : (PartOrd.nerveFunctor.obj (ordinalFaces.obj ⦋1⦌)).obj d,
      (PartOrd.nerveFunctor.map (edgeSupports f valid)).app d preimage = flag := by
  have inBranch (j : Fin (d.unop.len + 1)) : (flag.obj j).val ⊆ Finset.univ.image f := by
    have hj : (flag.obj j).val ⊆ (flag.obj (Fin.last d.unop.len)).val :=
      flag.monotone (Fin.le_last j)
    exact hj.trans lastInBranch
  let lifted : Fin (d.unop.len + 1) →o Chain 1 :=
    { toFun := fun j => pullSupport f (flag.obj j) (inBranch j)
      monotone' := by
        intro i j hij
        have hj : (flag.obj i).val ⊆ (flag.obj j).val := flag.monotone hij
        change Finset.univ.filter (fun w => f w ∈ (flag.obj i).val) ⊆
          Finset.univ.filter (fun w => f w ∈ (flag.obj j).val)
        intro w hw
        have h := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨h.1, hj h.2⟩ }
  refine ⟨lifted.monotone.functor, ?_⟩
  apply nerve.ext_of_isThin
  funext j
  apply Subtype.ext
  change (pullSupport f (flag.obj j) (inBranch j)).finset.image f = (flag.obj j).val
  exact pullSupport_image f (flag.obj j) (inBranch j)

/-- The last support selects an edge containing the whole flag. The preimage is a full simplex
whose image under the corresponding actual nerve leg is the original flag. -/
theorem degreewise_cover (d : SimplexCategoryᵒᵖ) (flag : (nerve Support).obj d) :
    ((flag.obj (Fin.last d.unop.len)).val ⊆ leftSupport ∧
      ∃ preimage : (PartOrd.nerveFunctor.obj (ordinalFaces.obj ⦋1⦌)).obj d,
        (PartOrd.nerveFunctor.map leftFaces).app d preimage = flag) ∨
    ((flag.obj (Fin.last d.unop.len)).val ⊆ rightSupport ∧
      ∃ preimage : (PartOrd.nerveFunctor.obj (ordinalFaces.obj ⦋1⦌)).obj d,
        (PartOrd.nerveFunctor.map rightFaces).app d preimage = flag) := by
  rcases (flag.obj (Fin.last d.unop.len)).property.2 with hl | hr
  · have image_left : (Finset.univ : Finset (Vertex 1)).image leftVertex = leftSupport :=
      by decide
    exact Or.inl ⟨hl, branch_image flag leftVertex (Or.inl (by decide)) (image_left.symm ▸ hl)⟩
  · have image_right : (Finset.univ : Finset (Vertex 1)).image rightVertex = rightSupport :=
      by decide
    exact Or.inr ⟨hr, branch_image flag rightVertex (Or.inr (by decide)) (image_right.symm ▸ hr)⟩

noncomputable abbrev chartNerve (n : ℕ) : SSet.{0} :=
  PartOrd.nerveFunctor.obj (ordinalFaces.obj ⦋n⦌)

noncomputable abbrev leftJoint : chartNerve 0 ⟶ chartNerve 1 :=
  PartOrd.nerveFunctor.map (ordinalFaces.map leftEndpoint)

noncomputable abbrev rightJoint : chartNerve 0 ⟶ chartNerve 1 :=
  PartOrd.nerveFunctor.map (ordinalFaces.map rightEndpoint)

noncomputable abbrev modelLeft : chartNerve 1 ⟶ nerve Support :=
  PartOrd.nerveFunctor.map leftFaces

noncomputable abbrev modelRight : chartNerve 1 ⟶ nerve Support :=
  PartOrd.nerveFunctor.map rightFaces

private theorem vertex_injective (i : Fin 3) :
    Function.Injective (fun v : Vertex 1 => (ULift.up (i.succAbove v.down) : Vertex 2)) := by
  intro x y h
  exact ULift.ext (Fin.succAbove_right_injective (congrArg ULift.down h))

private theorem nerve_leg_injective (d : SimplexCategoryᵒᵖ) (f : Vertex 1 → Vertex 2)
    (valid : (∀ v, f v ∈ leftSupport) ∨ (∀ v, f v ∈ rightSupport)) (hf : Function.Injective f) :
    Function.Injective (fun x : (chartNerve 1).obj d =>
      (PartOrd.nerveFunctor.map (edgeSupports f valid)).app d x) := by
  intro x y h
  apply nerve.ext_of_isThin
  funext j
  apply PartialOrder.NonemptyFiniteChains.ext
  apply Finset.image_injective hf
  exact congrArg (fun flag : (nerve Support).obj d => (flag.obj j).val) h

private theorem common_image (l r : Chain 1)
    (h : l.finset.image leftVertex = r.finset.image rightVertex) :
    l.finset.image leftVertex = jointSupport.val := by
  have hl : l.finset.image leftVertex ⊆ leftSupport :=
    Finset.image_subset_iff.mpr (fun v _ => (by decide : ∀ x, leftVertex x ∈ leftSupport) v)
  have hr : r.finset.image rightVertex ⊆ rightSupport :=
    Finset.image_subset_iff.mpr (fun v _ => (by decide : ∀ x, rightVertex x ∈ rightSupport) v)
  have intersection : leftSupport ∩ rightSupport = jointSupport.val := by decide
  have hsub : l.finset.image leftVertex ⊆ jointSupport.val := by
    intro v hv
    have hr' : v ∈ r.finset.image rightVertex := h ▸ hv
    have hv' : v ∈ leftSupport ∩ rightSupport := Finset.mem_inter.mpr ⟨hl hv, hr hr'⟩
    exact intersection ▸ hv'
  obtain ⟨w, hw⟩ := l.nonempty.image leftVertex
  have hw' : w = ULift.up (1 : Fin 3) := Finset.mem_singleton.mp (hsub hw)
  apply le_antisymm hsub
  intro v hv
  have hv' : v = ULift.up (1 : Fin 3) := Finset.mem_singleton.mp hv
  exact (hw'.trans hv'.symm) ▸ hw

private theorem joint_flag_unique {d : SimplexCategoryᵒᵖ} (x y : (chartNerve 0).obj d) : x = y := by
  have contains (s : Chain 0) (v : Vertex 0) : v ∈ s.finset := by
    obtain ⟨w, hw⟩ := s.nonempty
    have hwl := w.down.isLt
    have hvl := v.down.isLt
    have he : w = v := ULift.ext (Fin.ext (by omega))
    exact he ▸ hw
  change (x : (nerve (Chain 0)).obj d) = y
  apply nerve.ext_of_isThin
  funext j
  apply PartialOrder.NonemptyFiniteChains.ext
  ext v
  exact ⟨fun _ => contains (y.obj j) v, fun _ => contains (x.obj j) v⟩

private theorem joint_readback (d : SimplexCategoryᵒᵖ)
    (g : ordinalFaces.obj ⦋0⦌ ⟶ ordinalFaces.obj ⦋1⦌)
    (k : ordinalFaces.obj ⦋1⦌ ⟶ PartOrd.of Support)
    (h : g ≫ k = jointFaces) (z : (chartNerve 0).obj d) :
    (PartOrd.nerveFunctor.map k).app d ((PartOrd.nerveFunctor.map g).app d z) =
      (PartOrd.nerveFunctor.map jointFaces).app d z := by
  have hc : PartOrd.nerveFunctor.map g ≫ PartOrd.nerveFunctor.map k =
      PartOrd.nerveFunctor.map jointFaces := by
    rw [← PartOrd.nerveFunctor.map_comp, h]
  exact congrArg (fun m : chartNerve 0 ⟶ nerve Support => m.app d z) hc

/-- Two chart simplices have equal images exactly when they are the two restrictions of
one joint simplex. The statement is about whole flags, including repeated supports. -/
theorem exact_overlap (d : SimplexCategoryᵒᵖ) (l r : (chartNerve 1).obj d) :
    modelLeft.app d l = modelRight.app d r ↔
      ∃! z : (chartNerve 0).obj d, leftJoint.app d z = l ∧ rightJoint.app d z = r := by
  constructor
  · intro h
    let zero : Chain 0 := ⟨{ULift.up (0 : Fin 1)}, by decide, fun u v => le_total u.val v.val⟩
    let constant : Fin (d.unop.len + 1) →o Chain 0 := ⟨fun _ => zero, fun _ _ _ => le_rfl⟩
    let z : (chartNerve 0).obj d := constant.monotone.functor
    have common : (PartOrd.nerveFunctor.map jointFaces).app d z = modelLeft.app d l := by
      apply nerve.ext_of_isThin
      funext j
      apply Subtype.ext
      have hj := congrArg (fun flag : (nerve Support).obj d => (flag.obj j).val) h
      change (l.obj j : Chain 1).finset.image leftVertex =
        (r.obj j : Chain 1).finset.image rightVertex at hj
      change jointSupport.val = (l.obj j : Chain 1).finset.image leftVertex
      exact (common_image _ _ hj).symm
    refine ⟨z, ⟨?_, ?_⟩, fun z' _ => joint_flag_unique z' z⟩
    · apply nerve_leg_injective d leftVertex (Or.inl (by decide)) (vertex_injective 2)
      exact (joint_readback d _ _ left_joint z).trans common
    · apply nerve_leg_injective d rightVertex (Or.inr (by decide)) (vertex_injective 0)
      exact (joint_readback d _ _ right_joint z).trans (common.trans h)
  · rintro ⟨z, ⟨hl, hr⟩, _⟩
    rw [← hl, ← hr]
    exact (joint_readback d _ _ left_joint z).trans (joint_readback d _ _ right_joint z).symm

/-- The literal left chart injection is injective in every degree. -/
theorem left_chart_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (fun flag : (chartNerve 1).obj d => modelLeft.app d flag) :=
  nerve_leg_injective d leftVertex (Or.inl (by decide)) (vertex_injective 2)

/-- The literal right chart injection is injective in every degree. -/
theorem right_chart_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (fun flag : (chartNerve 1).obj d => modelRight.app d flag) :=
  nerve_leg_injective d rightVertex (Or.inr (by decide)) (vertex_injective 0)

private theorem model_commutes : leftJoint ≫ modelLeft = rightJoint ≫ modelRight := by
  change PartOrd.nerveFunctor.map (ordinalFaces.map leftEndpoint) ≫
      PartOrd.nerveFunctor.map leftFaces =
    PartOrd.nerveFunctor.map (ordinalFaces.map rightEndpoint) ≫ PartOrd.nerveFunctor.map rightFaces
  simp only [← PartOrd.nerveFunctor.map_comp, left_joint, right_joint]

private theorem type_pushout_of_cover {J L R Z : Type} (a : J ⟶ L) (b : J ⟶ R)
    (left : L ⟶ Z) (right : R ⟶ Z) (comm : a ≫ left = b ≫ right)
    (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (cover : ∀ v : Z, (∃ x : L, left x = v) ∨ ∃ y : R, right y = v)
    (overlap : ∀ (x : L) (y : R), left x = right y → ∃ z : J, a z = x ∧ b z = y) :
    IsPushout a b left right := by
  let image : L ⊕ R → Z := Sum.elim (fun x => left x) (fun y => right y)
  have lifts (v : Z) : ∃ u : L ⊕ R, image u = v := by
    rcases cover v with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  let pick (v : Z) : L ⊕ R := (lifts v).choose
  have pick_image (v : Z) : image (pick v) = v := (lifts v).choose_spec
  let read (s : PushoutCocone a b) : L ⊕ R → s.pt :=
    Sum.elim (fun x => s.inl x) (fun y => s.inr y)
  have mixed (s : PushoutCocone a b) (x : L) (y : R) (he : left x = right y) :
      s.inl x = s.inr y := by
    obtain ⟨z, hzL, hzR⟩ := overlap x y he
    have h := ConcreteCategory.congr_hom s.condition z
    change s.inl (a z) = s.inr (b z) at h
    rw [hzL, hzR] at h
    exact h
  have independent (s : PushoutCocone a b) (u v : L ⊕ R) (he : image u = image v) :
      read s u = read s v := by
    cases u <;> cases v
    · exact congrArg (fun x : L => s.inl x) (leftInj he)
    · exact mixed s _ _ he
    · exact (mixed s _ _ he.symm).symm
    · exact congrArg (fun y : R => s.inr y) (rightInj he)
  let descend (s : PushoutCocone a b) : Z ⟶ s.pt := ↾fun v => read s (pick v)
  have left_fac (s : PushoutCocone a b) (x : L) : descend s (left x) = s.inl x :=
    independent s (pick (left x)) (Sum.inl x) (pick_image (left x))
  have right_fac (s : PushoutCocone a b) (y : R) : descend s (right y) = s.inr y :=
    independent s (pick (right y)) (Sum.inr y) (pick_image (right y))
  refine { w := comm, isColimit' := ⟨PushoutCocone.IsColimit.mk comm descend ?_ ?_ ?_⟩ }
  · intro s
    exact ConcreteCategory.ext (TypeCat.Fun.ext (funext (left_fac s)))
  · intro s
    exact ConcreteCategory.ext (TypeCat.Fun.ext (funext (right_fac s)))
  · intro s m hl hr
    apply ConcreteCategory.ext
    apply TypeCat.Fun.ext
    funext v
    rcases cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (ConcreteCategory.congr_hom hl x).trans (left_fac s x).symm
    · exact (ConcreteCategory.congr_hom hr y).trans (right_fac s y).symm

/-- The actual two edge-chart maps form the pushout of the joint maps in each degree. -/
theorem support_pushout_app (d : SimplexCategoryᵒᵖ) :
    IsPushout (leftJoint.app d) (rightJoint.app d) (modelLeft.app d) (modelRight.app d) := by
  apply type_pushout_of_cover _ _ _ _
  · exact congrArg (fun m : chartNerve 0 ⟶ nerve Support => m.app d) model_commutes
  · exact left_chart_injective d
  · exact right_chart_injective d
  · intro flag
    rcases degreewise_cover d flag with hl | hr
    · exact Or.inl hl.2
    · exact Or.inr hr.2
  · intro x y h
    obtain ⟨z, hz, _⟩ := (exact_overlap d x y).mp h
    exact ⟨z, hz⟩

/-- The support nerve of the inner two-horn is the pushout along the actual joint injections. -/
theorem support_pushout : IsPushout leftJoint rightJoint modelLeft modelRight :=
  IsPushout.of_forall_isPushout_app support_pushout_app

end MathlibExtTest.SubdivisionHornJoint
