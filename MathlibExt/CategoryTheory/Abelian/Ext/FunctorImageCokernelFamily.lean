/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelUniversal
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Functorial families of Ext-image cokernels

The degreewise cokernels of an exact additive functor form a family over
`Cᵒᵖ × C`. The maps use the actual contravariant and covariant endpoint
maps. The target Ext family is native `extFunctor`, pulled back along the
coefficient functor; its image subgroup and quotient give a categorical
cokernel in the functor category. A natural target reader killing the source
image has a unique natural quotient reader.

The family is valued in additive commutative groups. No joint additivity
of the two endpoint variables, target-ideal property or quotient algebra
structure is asserted.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The native target Ext bifunctor pulled back along the two actual coefficient endpoints. -/
def targetExtFamily (n : ℕ) : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD} :=
  Functor.prod F.op F ⋙ Functor.uncurry.obj (extFunctor (C := D) n)

/-- The target-family map is the native Yoneda composition with the mapped endpoint maps. -/
@[simp]
theorem targetExtFamily_map_apply (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q)
    (a : Ext.{eD} (F.obj P.1.unop) (F.obj P.2) n) :
    ((targetExtFamily F n).map f).hom a =
      ((Ext.mk₀ (F.map f.1.unop)).comp a (zero_add n)).comp
        (Ext.mk₀ (F.map f.2)) (add_zero n) := rfl

private def endpointMap (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q) :
    Cokernel F P.1.unop P.2 n →+ Cokernel F Q.1.unop Q.2 n :=
  (postFromSource F (Ext.mk₀ f.2) (add_zero n)).comp
    (preFromSource F (Ext.mk₀ f.1.unop) (zero_add n))

private theorem endpointMap_id (n : ℕ) (P : Cᵒᵖ × C) :
    endpointMap F n (𝟙 P) = AddMonoidHom.id (Cokernel F P.1.unop P.2 n) := by
  simp only [endpointMap, prod_id_fst, prod_id_snd, unop_id,
    preFromSource_id, postFromSource_id, AddMonoidHom.id_comp]

private theorem endpointMap_comp (n : ℕ) {P Q R : Cᵒᵖ × C}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    endpointMap F n (f ≫ g) = (endpointMap F n g).comp (endpointMap F n f) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change
    (((Ext.mk₀ (F.map (g.1.unop ≫ f.1.unop))).comp a (zero_add n)).comp
      (Ext.mk₀ (F.map (f.2 ≫ g.2))) (add_zero n) :
        Cokernel F R.1.unop R.2 n) =
    (((Ext.mk₀ (F.map g.1.unop)).comp
      (((Ext.mk₀ (F.map f.1.unop)).comp a (zero_add n)).comp
        (Ext.mk₀ (F.map f.2)) (add_zero n)) (zero_add n)).comp
      (Ext.mk₀ (F.map g.2)) (add_zero n) : Cokernel F R.1.unop R.2 n)
  rw [F.map_comp, F.map_comp,
    ← Ext.mk₀_comp_mk₀ (F.map g.1.unop) (F.map f.1.unop),
    ← Ext.mk₀_comp_mk₀ (F.map f.2) (F.map g.2)]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

/-- The image cokernel family, contravariant in its first endpoint and covariant in its second. -/
def family (n : ℕ) : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD} where
  obj P := AddCommGrpCat.of (Cokernel F P.1.unop P.2 n)
  map f := AddCommGrpCat.ofHom (endpointMap F n f)
  map_id P := by
    apply AddCommGrpCat.Hom.ext
    exact endpointMap_id F n P
  map_comp f g := by
    apply AddCommGrpCat.Hom.ext
    exact endpointMap_comp F n f g

/-- The family map computes on a representative by the actual target endpoint maps. -/
@[simp]
theorem family_map_mk (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q)
    (a : Ext.{eD} (F.obj P.1.unop) (F.obj P.2) n) :
    ((family F n).map f).hom (a : Cokernel F P.1.unop P.2 n) =
      (((Ext.mk₀ (F.map f.1.unop)).comp a (zero_add n)).comp
        (Ext.mk₀ (F.map f.2)) (add_zero n) : Cokernel F Q.1.unop Q.2 n) := rfl

private theorem targetExtFamily_source_map (n : ℕ) {P Q : Cᵒᵖ × C}
    (f : P ⟶ Q) (a : Ext.{eC} P.1.unop P.2 n) :
    ((targetExtFamily F n).map f).hom (a.mapExactFunctor F) =
      (((Ext.mk₀ f.1.unop).comp a (zero_add n)).comp
        (Ext.mk₀ f.2) (add_zero n)).mapExactFunctor F := by
  rw [targetExtFamily_map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]

private def imageFamilyMap (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q) :
    image F P.1.unop P.2 n →+ image F Q.1.unop Q.2 n :=
  AddMonoidHom.codRestrict
    (((targetExtFamily F n).map f).hom.comp (image F P.1.unop P.2 n).subtype)
    (image F Q.1.unop Q.2 n) (by
      intro x
      obtain ⟨a, ha⟩ := x.property
      refine ⟨((Ext.mk₀ f.1.unop).comp a (zero_add n)).comp
        (Ext.mk₀ f.2) (add_zero n), ?_⟩
      change _ = ((targetExtFamily F n).map f).hom x.1
      rw [← ha]
      exact (targetExtFamily_source_map F n f a).symm)

/-- The actual source-image subgroups form a target-universe family. -/
def imageFamily (n : ℕ) : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD} where
  obj P := AddCommGrpCat.of (image F P.1.unop P.2 n)
  map f := AddCommGrpCat.ofHom (imageFamilyMap F n f)
  map_id P := by
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((targetExtFamily F n).map_id P) x.1
  map_comp f g := by
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((targetExtFamily F n).map_comp f g) x.1

/-- The source-image inclusion is a natural transformation into the target Ext family. -/
def imageFamilyInclusion (n : ℕ) : imageFamily F n ⟶ targetExtFamily F n where
  app P := imageInclusion F P.1.unop P.2 n
  naturality f := by
    ext x
    rfl

/-- The degreewise quotient maps are natural in both endpoints. -/
def familyProjection (n : ℕ) : targetExtFamily F n ⟶ family F n where
  app P := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (image F P.1.unop P.2 n))
  naturality f := by
    ext a
    rfl

private theorem imageFamilyInclusion_projection (n : ℕ) :
    imageFamilyInclusion F n ≫ familyProjection F n = 0 := by
  ext P a
  exact (QuotientAddGroup.eq_zero_iff _).mpr a.property

private theorem familyReader_killsSource (n : ℕ)
    {W : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD}} (g : targetExtFamily F n ⟶ W)
    (hg : imageFamilyInclusion F n ≫ g = 0) (P : Cᵒᵖ × C)
    (a : Ext.{eC} P.1.unop P.2 n) :
    (g.app P).hom (a.mapExactFunctor F) = 0 := by
  have ha : a.mapExactFunctor F ∈ image F P.1.unop P.2 n := ⟨a, rfl⟩
  have h := congrArg (fun t => t.app P) hg
  exact ConcreteCategory.congr_hom h ⟨a.mapExactFunctor F, ha⟩

/-- A natural reader killing the image family descends to a natural quotient reader. -/
def descFamily (n : ℕ) {W : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD}}
    (g : targetExtFamily F n ⟶ W) (hg : imageFamilyInclusion F n ≫ g = 0) :
    family F n ⟶ W where
  app P := AddCommGrpCat.ofHom
    (desc F P.1.unop P.2 n (g.app P).hom (familyReader_killsSource F n g hg P))
  naturality {P Q} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    change (g.app Q).hom (((targetExtFamily F n).map f).hom a) =
      (W.map f).hom ((g.app P).hom a)
    exact ConcreteCategory.congr_hom (g.naturality f) a

/-- The quotient-family reader factors the original natural reader. -/
@[reassoc]
theorem descFamily_fac (n : ℕ) {W : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD}}
    (g : targetExtFamily F n ⟶ W) (hg : imageFamilyInclusion F n ≫ g = 0) :
    familyProjection F n ≫ descFamily F n g hg = g := by
  ext P a
  rfl

/-- No two natural quotient readers can have the same representative factorization. -/
theorem descFamily_unique (n : ℕ) {W : Cᵒᵖ × C ⥤ AddCommGrpCat.{eD}}
    (g : targetExtFamily F n ⟶ W) (hg : imageFamilyInclusion F n ≫ g = 0)
    (t : family F n ⟶ W) (ht : familyProjection F n ≫ t = g) :
    t = descFamily F n g hg := by
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  exact ConcreteCategory.congr_hom (congrArg (fun v => v.app P) ht) a

/-- The image quotient family is an actual cokernel cofork in the functor category. -/
def familyCofork (n : ℕ) : CokernelCofork (imageFamilyInclusion F n) :=
  CokernelCofork.ofπ (familyProjection F n) (imageFamilyInclusion_projection F n)

/-- The cokernel universal property is natural over the full endpoint category. -/
def familyCoforkIsColimit (n : ℕ) : IsColimit (familyCofork F n) :=
  CokernelCofork.IsColimit.ofπ (familyProjection F n)
    (imageFamilyInclusion_projection F n)
    (fun g hg => descFamily F n g hg)
    (fun g hg => descFamily_fac F n g hg)
    (fun g hg t ht => descFamily_unique F n g hg t ht)

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
