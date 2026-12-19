/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelFamily
public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientChange

/-!
# Coefficient cospans of Ext-image cokernel families

An arbitrary natural transformation of exact additive coefficient functors
gives a cospan through a mixed-endpoint cokernel family. The two cospan maps
are natural in both source endpoints. Composing coefficient transformations
extends the mixed family on either side; the two middle routes agree by
native Yoneda associativity. No diagonal quotient map or invertibility of the
coefficient transformation is assumed.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G H T : C ⥤ D}
  [F.Additive] [G.Additive] [H.Additive] [T.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]

private def mixedEndpointMap (α : F ⟶ G) (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q) :
    MixedCokernel α P.1.unop P.2 n →+ MixedCokernel α Q.1.unop Q.2 n :=
  (postFromSourceMixed α (Ext.mk₀ f.2) (add_zero n)).comp
    (preFromSourceMixed α (Ext.mk₀ f.1.unop) (zero_add n))

private theorem mixedEndpointMap_id (α : F ⟶ G) (n : ℕ) (P : Cᵒᵖ × C) :
    mixedEndpointMap α n (𝟙 P) = AddMonoidHom.id (MixedCokernel α P.1.unop P.2 n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((Ext.mk₀ (F.map (𝟙 P.1.unop))).comp a (zero_add n)).comp
    (Ext.mk₀ (G.map (𝟙 P.2))) (add_zero n) : MixedCokernel α P.1.unop P.2 n) =
      (a : MixedCokernel α P.1.unop P.2 n)
  rw [F.map_id, G.map_id, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

private theorem mixedEndpointMap_comp (α : F ⟶ G) (n : ℕ)
    {P Q R : Cᵒᵖ × C} (f : P ⟶ Q) (g : Q ⟶ R) :
    mixedEndpointMap α n (f ≫ g) =
      (mixedEndpointMap α n g).comp (mixedEndpointMap α n f) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change
    (((Ext.mk₀ (F.map (g.1.unop ≫ f.1.unop))).comp a (zero_add n)).comp
      (Ext.mk₀ (G.map (f.2 ≫ g.2))) (add_zero n) : MixedCokernel α R.1.unop R.2 n) =
    (((Ext.mk₀ (F.map g.1.unop)).comp
      (((Ext.mk₀ (F.map f.1.unop)).comp a (zero_add n)).comp
        (Ext.mk₀ (G.map f.2)) (add_zero n)) (zero_add n)).comp
      (Ext.mk₀ (G.map g.2)) (add_zero n) : MixedCokernel α R.1.unop R.2 n)
  rw [F.map_comp, G.map_comp,
    ← Ext.mk₀_comp_mk₀ (F.map g.1.unop) (F.map f.1.unop),
    ← Ext.mk₀_comp_mk₀ (G.map f.2) (G.map g.2)]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

/-- The mixed cokernels of a coefficient transformation form an endpoint family. -/
def mixedFamily (α : F ⟶ G) (n : ℕ) : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD} where
  obj P := AddCommGrpCat.of (MixedCokernel α P.1.unop P.2 n)
  map f := AddCommGrpCat.ofHom (mixedEndpointMap α n f)
  map_id P := by
    apply AddCommGrpCat.Hom.ext
    exact mixedEndpointMap_id α n P
  map_comp f g := by
    apply AddCommGrpCat.Hom.ext
    exact mixedEndpointMap_comp α n f g

/-- The mixed-family map uses `F` on the first endpoint and `G` on the second. -/
@[simp]
theorem mixedFamily_map_mk (α : F ⟶ G) (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q)
    (a : Ext.{eD} (F.obj P.1.unop) (G.obj P.2) n) :
    ((mixedFamily α n).map f).hom (a : MixedCokernel α P.1.unop P.2 n) =
      (((Ext.mk₀ (F.map f.1.unop)).comp a (zero_add n)).comp
        (Ext.mk₀ (G.map f.2)) (add_zero n) : MixedCokernel α Q.1.unop Q.2 n) := rfl

/-- The left coefficient leg is natural over the full endpoint category. -/
def fromLeftFamily (α : F ⟶ G) (n : ℕ) : family F n ⟶ mixedFamily α n where
  app P := AddCommGrpCat.ofHom (fromLeft α P.1.unop P.2 n)
  naturality {P Q} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    simp only [family_map_mk, mixedFamily_map_mk, fromLeft_mk]
    apply congrArg (fun z => (z : MixedCokernel α Q.1.unop Q.2 n))
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    rw [Ext.mk₀_comp_mk₀, α.naturality f.2]

/-- The right coefficient leg is natural over the full endpoint category. -/
def fromRightFamily (α : F ⟶ G) (n : ℕ) : family G n ⟶ mixedFamily α n where
  app P := AddCommGrpCat.ofHom (fromRight α P.1.unop P.2 n)
  naturality {P Q} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    simp only [family_map_mk, mixedFamily_map_mk, fromRight_mk]
    apply congrArg (fun z => (z : MixedCokernel α Q.1.unop Q.2 n))
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    rw [Ext.mk₀_comp_mk₀, α.naturality f.1.unop]

private theorem mixedImage_extendRight (α : F ⟶ G) (β : G ⟶ H)
    (X Y : C) (n : ℕ) :
    mixedImage α X Y n ≤ (mixedImage (α ≫ β) X Y n).comap
      ((Ext.mk₀ (β.app Y)).postcomp (F.obj X) (add_zero n)) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  change (a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y ≫ β.app Y)) (add_zero n) =
    ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)).comp
      (Ext.mk₀ (β.app Y)) (add_zero n)
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

private theorem mixedImage_extendLeft (α : F ⟶ G) (β : G ⟶ H)
    (X Y : C) (n : ℕ) :
    mixedImage β X Y n ≤ (mixedImage (α ≫ β) X Y n).comap
      ((Ext.mk₀ (α.app X)).precomp (H.obj Y) (zero_add n)) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  change (a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y ≫ β.app Y)) (add_zero n) =
    (Ext.mk₀ (α.app X)).comp
      ((a.mapExactFunctor G).comp (Ext.mk₀ (β.app Y)) (add_zero n)) (zero_add n)
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp a α, Ext.comp_assoc_of_third_deg_zero]

/-- Extend the right endpoint of a mixed cokernel along the next coefficient transformation. -/
def extendRight (α : F ⟶ G) (β : G ⟶ H) (X Y : C) (n : ℕ) :
    MixedCokernel α X Y n →+ MixedCokernel (α ≫ β) X Y n :=
  QuotientAddGroup.map (mixedImage α X Y n) (mixedImage (α ≫ β) X Y n)
    ((Ext.mk₀ (β.app Y)).postcomp (F.obj X) (add_zero n))
    (mixedImage_extendRight α β X Y n)

/-- Extend the left endpoint of a mixed cokernel along the preceding coefficient transformation. -/
def extendLeft (α : F ⟶ G) (β : G ⟶ H) (X Y : C) (n : ℕ) :
    MixedCokernel β X Y n →+ MixedCokernel (α ≫ β) X Y n :=
  QuotientAddGroup.map (mixedImage β X Y n) (mixedImage (α ≫ β) X Y n)
    ((Ext.mk₀ (α.app X)).precomp (H.obj Y) (zero_add n))
    (mixedImage_extendLeft α β X Y n)

@[simp]
theorem extendRight_mk (α : F ⟶ G) (β : G ⟶ H) (X Y : C) (n : ℕ)
    (a : Ext.{eD} (F.obj X) (G.obj Y) n) :
    extendRight α β X Y n (a : MixedCokernel α X Y n) =
      (a.comp (Ext.mk₀ (β.app Y)) (add_zero n) : MixedCokernel (α ≫ β) X Y n) := rfl

@[simp]
theorem extendLeft_mk (α : F ⟶ G) (β : G ⟶ H) (X Y : C) (n : ℕ)
    (a : Ext.{eD} (G.obj X) (H.obj Y) n) :
    extendLeft α β X Y n (a : MixedCokernel β X Y n) =
      ((Ext.mk₀ (α.app X)).comp a (zero_add n) : MixedCokernel (α ≫ β) X Y n) := rfl

/-- Right coefficient extension is natural in the two source endpoints. -/
def extendRightFamily (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    mixedFamily α n ⟶ mixedFamily (α ≫ β) n where
  app P := AddCommGrpCat.ofHom (extendRight α β P.1.unop P.2 n)
  naturality {P Q} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    simp only [mixedFamily_map_mk, extendRight_mk]
    apply congrArg (fun z => (z : MixedCokernel (α ≫ β) Q.1.unop Q.2 n))
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    rw [Ext.mk₀_comp_mk₀, β.naturality f.2]

/-- Left coefficient extension is natural in the two source endpoints. -/
def extendLeftFamily (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    mixedFamily β n ⟶ mixedFamily (α ≫ β) n where
  app P := AddCommGrpCat.ofHom (extendLeft α β P.1.unop P.2 n)
  naturality {P Q} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    simp only [mixedFamily_map_mk, extendLeft_mk]
    apply congrArg (fun z => (z : MixedCokernel (α ≫ β) Q.1.unop Q.2 n))
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    rw [Ext.mk₀_comp_mk₀, α.naturality f.1.unop]

/-- Extending the left cospan leg gives the cospan leg of the actual composite. -/
theorem fromLeftFamily_extendRight (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    fromLeftFamily α n ≫ extendRightFamily α β n = fromLeftFamily (α ≫ β) n := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((a.comp (Ext.mk₀ (α.app P.2)) (add_zero n)).comp
    (Ext.mk₀ (β.app P.2)) (add_zero n) : MixedCokernel (α ≫ β) P.1.unop P.2 n) =
      (a.comp (Ext.mk₀ (α.app P.2 ≫ β.app P.2)) (add_zero n) :
        MixedCokernel (α ≫ β) P.1.unop P.2 n)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- Extending the right cospan leg gives the cospan leg of the actual composite. -/
theorem fromRightFamily_extendLeft (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    fromRightFamily β n ≫ extendLeftFamily α β n = fromRightFamily (α ≫ β) n := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((Ext.mk₀ (α.app P.1.unop)).comp
    ((Ext.mk₀ (β.app P.1.unop)).comp a (zero_add n)) (zero_add n) :
      MixedCokernel (α ≫ β) P.1.unop P.2 n) =
    ((Ext.mk₀ (α.app P.1.unop ≫ β.app P.1.unop)).comp a (zero_add n) :
      MixedCokernel (α ≫ β) P.1.unop P.2 n)
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- The two genuine mixed-endpoint routes from the middle coefficient quotient agree. -/
theorem coefficientFamily_interchange (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    fromRightFamily α n ≫ extendRightFamily α β n =
      fromLeftFamily β n ≫ extendLeftFamily α β n := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((Ext.mk₀ (α.app P.1.unop)).comp a (zero_add n)).comp
    (Ext.mk₀ (β.app P.2)) (add_zero n) : MixedCokernel (α ≫ β) P.1.unop P.2 n) =
      ((Ext.mk₀ (α.app P.1.unop)).comp
        (a.comp (Ext.mk₀ (β.app P.2)) (add_zero n)) (zero_add n) :
          MixedCokernel (α ≫ β) P.1.unop P.2 n)
  rw [Ext.comp_assoc_of_third_deg_zero]

private theorem mixedFamily_eqToHom_mk {α β : F ⟶ G} (h : α = β) (n : ℕ)
    (P : Cᵒᵖ × C) (a : Ext.{eD} (F.obj P.1.unop) (G.obj P.2) n) :
    ((eqToHom (congrArg (fun η => mixedFamily η n) h)).app P).hom
      (a : MixedCokernel α P.1.unop P.2 n) =
        (a : MixedCokernel β P.1.unop P.2 n) := by
  subst h
  rfl

/-- Right extensions compose with the actual associativity transport of coefficient transformations. -/
theorem extendRightFamily_assoc (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ T) (n : ℕ) :
    extendRightFamily α β n ≫ extendRightFamily (α ≫ β) γ n ≫
        eqToHom (congrArg (fun η => mixedFamily η n) (Category.assoc α β γ)) =
      extendRightFamily α (β ≫ γ) n := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    mixedFamily_eqToHom_mk, extendRight_mk]
  apply congrArg (fun z => (z : MixedCokernel (α ≫ β ≫ γ) P.1.unop P.2 n))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- Left extensions compose with the same earned coefficient associativity transport. -/
theorem extendLeftFamily_assoc (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ T) (n : ℕ) :
    extendLeftFamily β γ n ≫ extendLeftFamily α (β ≫ γ) n =
      extendLeftFamily (α ≫ β) γ n ≫
        eqToHom (congrArg (fun η => mixedFamily η n) (Category.assoc α β γ)) := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    mixedFamily_eqToHom_mk, extendLeft_mk]
  apply congrArg (fun z => (z : MixedCokernel (α ≫ β ≫ γ) P.1.unop P.2 n))
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
