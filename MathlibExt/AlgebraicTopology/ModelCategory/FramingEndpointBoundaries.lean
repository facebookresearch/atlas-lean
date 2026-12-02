/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FramingEndpoints
public import MathlibExt.AlgebraicTopology.SimplexCategory.Reedy

/-!
# Actual finite free endpoint boundaries

In positive degree, the original free cosimplicial endpoint cocone is
already its latching colimit. Dually, the original cofree simplicial
endpoint cone is already its matching limit. The universal maps retain
every original vertex and every original comparison triangle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uC vC

open CategoryTheory Limits Simplicial
open SimplexCategory.ReedyBoundaries

namespace HomotopicalAlgebra.FramingEndpoints

/-- Every original vertex determines its actual positive-degree latching object. -/
def latchingVertex (j : SimplexCategory) (hj : 0 < j.len) (g : ⦋0⦌ ⟶ j) :
    SimplexCategory.reedy.Latching j := by
  let _ : Mono g := SimplexCategory.mono_iff_injective.mpr (fun x y _ => @Subsingleton.elim (Fin
    1) inferInstance x y)
  exact SimplexCategory.reedy.latchingMk g ((SimplexCategory.reedy_direct g).2 inferInstance) hj

/-- Each original lower vertex gives its actual latching comparison triangle. -/
def latchingVertexComparison (j : SimplexCategory) (hj : 0 < j.len)
    (a : SimplexCategory.reedy.Latching j) (h : ⦋0⦌ ⟶ SimplexCategory.reedy.latchingSource a) :
    latchingVertex j hj (h ≫ SimplexCategory.reedy.latchingArrow a) ⟶ a := by
  let _ : Mono h := SimplexCategory.mono_iff_injective.mpr (fun x y _ => @Subsingleton.elim (Fin
    1) inferInstance x y)
  exact ObjectProperty.homMk
    (Over.homMk ⟨h, (SimplexCategory.reedy_direct h).2 inferInstance⟩ (by
      apply WideSubcategory.hom_ext SimplexCategory.reedy.direct
      rfl))

/-- The latching comparison retains the same original vertex map. -/
theorem latchingVertexComparison_map (j : SimplexCategory) (hj : 0 < j.len)
    (a : SimplexCategory.reedy.Latching j) (h : ⦋0⦌ ⟶ SimplexCategory.reedy.latchingSource a) :
    SimplexCategory.reedy.latchingComparison (latchingVertexComparison j hj a h) = h := rfl

/-- Every original vertex determines its actual positive-degree matching object in the opposite
  simplex category. -/
def matchingVertex (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len) (g : j ⟶ Opposite.op ⦋0⦌) :
    SimplexCategory.reedyOp.Matching j := by
  let _ : Mono g.unop :=
    SimplexCategory.mono_iff_injective.mpr (fun x y _ => @Subsingleton.elim (Fin 1) inferInstance
      x y)
  exact SimplexCategory.reedyOp.matchingMk g
    ((SimplexCategory.reedyOp_inverse g).2 inferInstance) hj

/-- Each original lower projection gives its actual matching comparison triangle. -/
def matchingVertexComparison (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len)
    (a : SimplexCategory.reedyOp.Matching j)
    (h : SimplexCategory.reedyOp.matchingTarget a ⟶ Opposite.op ⦋0⦌) :
    a ⟶ matchingVertex j hj (SimplexCategory.reedyOp.matchingArrow a ≫ h) := by
  let _ : Mono h.unop :=
    SimplexCategory.mono_iff_injective.mpr (fun x y _ => @Subsingleton.elim (Fin 1) inferInstance
      x y)
  exact ObjectProperty.homMk
    (Under.homMk ⟨h, (SimplexCategory.reedyOp_inverse h).2 inferInstance⟩ (by
      apply WideSubcategory.hom_ext SimplexCategory.reedyOp.inverse
      rfl))

/-- The matching comparison retains the same original projection map. -/
theorem matchingVertexComparison_map (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len)
    (a : SimplexCategory.reedyOp.Matching j)
    (h : SimplexCategory.reedyOp.matchingTarget a ⟶ Opposite.op ⦋0⦌) :
    SimplexCategory.reedyOp.matchingComparison (matchingVertexComparison j hj a h) = h := rfl

variable {C : Type uC} [Category.{vC} C]

section Latching

variable [HasFiniteColimits C]

/-- The original free endpoint diagram sends each original summand by the original simplex map. -/
@[reassoc]
theorem leftFree_map_ι (X : C) {i j : SimplexCategory} (f : i ⟶ j) (g : ⦋0⦌ ⟶ i) :
    Sigma.ι (fun _ : ⦋0⦌ ⟶ i => X) g ≫ (leftFree.obj X).map f =
      Sigma.ι (fun _ : ⦋0⦌ ⟶ j => X) (g ≫ f) := by
  simp [leftFree, evaluationLeftAdjoint]

set_option backward.isDefEq.respectTransparency false in
/-- The whole original positive-degree free endpoint cocone is its actual latching colimit. -/
def leftFreeLatchingIsColimit (X : C) (j : SimplexCategory) (hj : 0 < j.len) :
    IsColimit (SimplexCategory.reedy.latchingCocone (leftFree.obj X) j) where
  desc s := Sigma.desc (fun g : ⦋0⦌ ⟶ j =>
    Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌) ≫ s.ι.app (latchingVertex j hj g))
  fac s a := by
    apply Sigma.hom_ext
    intro h
    change Sigma.ι (fun _ : ⦋0⦌ ⟶ SimplexCategory.reedy.latchingSource a => X) h ≫
        (leftFree.obj X).map (SimplexCategory.reedy.latchingArrow a) ≫
          Sigma.desc (fun g : ⦋0⦌ ⟶ j =>
            Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌) ≫ s.ι.app (latchingVertex j hj g)) =
      Sigma.ι (fun _ : ⦋0⦌ ⟶ SimplexCategory.reedy.latchingSource a => X) h ≫ s.ι.app a
    rw [← Category.assoc, leftFree_map_ι, Sigma.ι_comp_desc]
    have hn := s.ι.naturality (latchingVertexComparison j hj a h)
    change (leftFree.obj X).map h ≫ s.ι.app a =
      s.ι.app (latchingVertex j hj (h ≫ SimplexCategory.reedy.latchingArrow a)) ≫ 𝟙 s.pt at hn
    have hn0 : (leftFree.obj X).map h ≫ s.ι.app a =
        s.ι.app (latchingVertex j hj (h ≫ SimplexCategory.reedy.latchingArrow a)) :=
      hn.trans (Category.comp_id _)
    have hc := congrArg (fun m => Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌) ≫ m) hn0
    rw [← Category.assoc, leftFree_map_ι] at hc
    simpa only [Category.id_comp] using hc.symm
  uniq s m hm := by
    apply Sigma.hom_ext
    intro g
    have hn := hm (latchingVertex j hj g)
    change (leftFree.obj X).map g ≫ m = s.ι.app (latchingVertex j hj g) at hn
    have hc := congrArg (fun k => Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌) ≫ k) hn
    rw [← Category.assoc, leftFree_map_ι] at hc
    rw [Sigma.ι_comp_desc]
    simpa only [Category.id_comp] using hc

/-- The actual positive-degree free latching map is the isomorphism of those same complete colimits.
-/
theorem leftFreeLatchingMap_isIso (X : C) (j : SimplexCategory) (hj : 0 < j.len) :
    IsIso (cosimplicialLatchingMap (leftFree.obj X) j) :=
  ((colimit.isColimit (SimplexCategory.reedy.latchingDiagram (leftFree.obj X)
    j)).coconePointUniqueUpToIso
    (leftFreeLatchingIsColimit X j hj)).isIso_hom

end Latching

section Matching

variable [HasFiniteLimits C]

/-- The original cofree endpoint diagram sends each original projection by the original simplex map.
-/
@[reassoc]
theorem rightFree_map_π (X : C) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) (g : j ⟶ Opposite.op ⦋0⦌) :
    (rightFree.obj X).map f ≫ Pi.π (fun _ : j ⟶ Opposite.op ⦋0⦌ => X) g =
      Pi.π (fun _ : i ⟶ Opposite.op ⦋0⦌ => X) (f ≫ g) := by
  simp [rightFree, evaluationRightAdjoint]

set_option backward.isDefEq.respectTransparency false in
/-- The whole original positive-degree cofree endpoint cone is its actual matching limit. -/
def rightFreeMatchingIsLimit (X : C) (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len) :
    IsLimit (SimplexCategory.reedyOp.matchingCone (rightFree.obj X) j) where
  lift s := Pi.lift (fun g : j ⟶ Opposite.op ⦋0⦌ =>
    s.π.app (matchingVertex j hj g) ≫
      Pi.π (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X) (𝟙 (Opposite.op
        ⦋0⦌)))
  fac s a := by
    apply Pi.hom_ext
    intro h
    change (Pi.lift (fun g : j ⟶ Opposite.op ⦋0⦌ =>
        s.π.app (matchingVertex j hj g) ≫
          Pi.π (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X) (𝟙
            (Opposite.op ⦋0⦌))) ≫
        (rightFree.obj X).map (SimplexCategory.reedyOp.matchingArrow a)) ≫
          Pi.π (fun _ : SimplexCategory.reedyOp.matchingTarget a ⟶ Opposite.op ⦋0⦌ => X) h =
      s.π.app a ≫ Pi.π (fun _ : SimplexCategory.reedyOp.matchingTarget a ⟶ Opposite.op ⦋0⦌ => X) h
    rw [Category.assoc, rightFree_map_π, Pi.lift_comp_π]
    have hn := s.π.naturality (matchingVertexComparison j hj a h)
    change 𝟙 s.pt ≫ s.π.app
        (matchingVertex j hj (SimplexCategory.reedyOp.matchingArrow a ≫ h)) =
      s.π.app a ≫ (rightFree.obj X).map h at hn
    rw [Category.id_comp] at hn
    have hc := congrArg (fun m => m ≫
      Pi.π (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X) (𝟙 (Opposite.op
        ⦋0⦌))) hn
    rw [Category.assoc, rightFree_map_π] at hc
    simpa only [Category.comp_id] using hc
  uniq s m hm := by
    apply Pi.hom_ext
    intro g
    have hn := hm (matchingVertex j hj g)
    change m ≫ (rightFree.obj X).map g = s.π.app (matchingVertex j hj g) at hn
    have hc := congrArg (fun k => k ≫
      Pi.π (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X) (𝟙 (Opposite.op
        ⦋0⦌))) hn
    rw [Category.assoc, rightFree_map_π] at hc
    rw [Pi.lift_comp_π]
    simpa only [Category.comp_id] using hc

/-- The actual positive-degree cofree matching map is the isomorphism of those same complete limits.
-/
theorem rightFreeMatchingMap_isIso (X : C) (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len) :
    IsIso (simplicialMatchingMap (rightFree.obj X) j) :=
  ((rightFreeMatchingIsLimit X j hj).conePointUniqueUpToIso
    (limit.isLimit (SimplexCategory.reedyOp.matchingDiagram (rightFree.obj X) j))).isIso_hom

end Matching

end HomotopicalAlgebra.FramingEndpoints
