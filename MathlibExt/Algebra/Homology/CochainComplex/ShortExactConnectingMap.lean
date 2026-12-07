/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject

/-!
# Connecting morphisms of degreewise split short exact sequences

For an actual short exact sequence of cochain complexes and actual splittings
in each degree, the native splitting cocycle induces the ordinary connecting
morphism. The comparison holds in every integer cohomological degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The connecting morphism of an actual degreewise split short exact sequence
is the homology shift map of its native splitting cocycle. -/
theorem δ_eq_shiftMap_homOfDegreewiseSplit
    {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact)
    (σ : ∀ i, (S.map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).Splitting)
    (n n' : ℤ) (hnn' : n + 1 = n') :
    hS.δ n n' hnn' =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.homOfDegreewiseSplit S σ) n n' (by omega) := by
  subst n'
  let φ : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧ :=
    CochainComplex.homOfDegreewiseSplit S σ
  let E₀ := HomologicalComplex.eval C (ComplexShape.up ℤ) n
  let E₁ := HomologicalComplex.eval C (ComplexShape.up ℤ) (n + 1)
  let S₀ := S.map E₀
  let S₁ := S.map E₁
  let A := S.X₃.cycles n
  let x₃₀ : A ⟶ S₀.X₃ := S.X₃.iCycles n
  let d₂ : S₀.X₂ ⟶ S₁.X₂ := S.X₂.d n (n + 1)
  let d₃ : S₀.X₃ ⟶ S₁.X₃ := S.X₃.d n (n + 1)
  let x₂₀ : A ⟶ S₀.X₂ := x₃₀ ≫ (σ n).s
  let x₂₁ : A ⟶ S₁.X₂ := x₂₀ ≫ d₂
  let x₁₁ : A ⟶ S₁.X₁ := x₂₁ ≫ (σ (n + 1)).r
  have hx₂₀ : x₂₀ ≫ S₀.g = x₃₀ := by
    dsimp only [x₂₀]
    rw [Category.assoc, (σ n).s_g, Category.comp_id]
  have hcomm : d₂ ≫ S₁.g = S₀.g ≫ d₃ := by
    dsimp only [d₂, d₃, S₀, S₁, E₀, E₁]
    simpa only [ShortComplex.map_g, HomologicalComplex.eval_map] using
      (S.g.comm n (n + 1)).symm
  have hx₃₀ : x₃₀ ≫ d₃ = 0 := by
    dsimp only [x₃₀, d₃]
    exact S.X₃.iCycles_d n (n + 1)
  have hcycle₁ : x₂₁ ≫ S₁.g = 0 := by
    dsimp only [x₂₁]
    rw [Category.assoc, hcomm, ← Category.assoc, hx₂₀, hx₃₀]
  have hx₁₁ : x₁₁ ≫ S₁.f = x₂₁ := by
    dsimp only [x₁₁]
    rw [Category.assoc, (σ (n + 1)).r_f]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hcycle₁, zero_comp, sub_zero]
  let x₃ : A ⟶ S.X₃.X n := x₃₀
  let x₂ : A ⟶ S.X₂.X n := x₂₀
  let x₁ : A ⟶ S.X₁.X (n + 1) := x₁₁
  have hx₃ : x₃ ≫ S.X₃.d n (n + 1) = 0 := by
    simpa only [x₃, x₃₀, d₃, S₀, S₁, E₀, E₁,
      ShortComplex.map_X₃, HomologicalComplex.eval_obj] using hx₃₀
  have hx₂ : x₂ ≫ S.g.f n = x₃ := by
    simpa only [x₂, x₃, x₂₀, x₃₀, S₀, E₀,
      ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_g, HomologicalComplex.eval_obj,
      HomologicalComplex.eval_map] using hx₂₀
  have hx₁ :
      x₁ ≫ S.f.f (n + 1) = x₂ ≫ S.X₂.d n (n + 1) := by
    simpa only [x₁, x₂, x₁₁, x₂₁, x₂₀, d₂, S₀, S₁, E₀, E₁,
      ShortComplex.map_X₁, ShortComplex.map_X₂,
      ShortComplex.map_f, HomologicalComplex.eval_obj,
      HomologicalComplex.eval_map] using hx₁₁
  have hx₁cycle : x₁ ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
    have := hS.mono_f
    rw [← cancel_mono (S.f.f (n + 2)), Category.assoc, ← S.f.comm,
      reassoc_of% hx₁, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  have hnext : (ComplexShape.up ℤ).next n = n + 1 :=
    CochainComplex.next ℤ n
  have hnext' : (ComplexShape.up ℤ).next (n + 1) = n + 2 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      (CochainComplex.next ℤ (n + 1))
  have hlift₃ :
      S.X₃.liftCycles x₃ (n + 1) hnext hx₃ = 𝟙 _ := by
    rw [← cancel_mono (S.X₃.iCycles n),
      HomologicalComplex.liftCycles_i, Category.id_comp]
  have hδ := hS.δ_eq n (n + 1) rfl x₃ hx₃ x₂ hx₂ x₁ hx₁
    (n + 2) hnext'
  rw [hlift₃, Category.id_comp] at hδ
  have hφf :
      x₃ ≫ φ.f n ≫
          (CochainComplex.shiftFunctorObjXIso S.X₁ 1 n (n + 1)
            (by omega)).hom = x₁ := by
    dsimp only [φ, x₁, x₂, x₁₁, x₂₁, x₂₀, x₃, x₃₀,
      d₂, S₀, S₁, E₀, E₁]
    rw [CochainComplex.homOfDegreewiseSplit_f]
    simp only [CochainComplex.cocycleOfDegreewiseSplit,
      CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.mk_v,
      CochainComplex.shiftFunctorObjXIso,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    cat_disch
  let y : A ⟶ S.X₁.X (n + 1) :=
    (x₃ ≫ φ.f n) ≫
      (CochainComplex.shiftFunctorObjXIso S.X₁ 1 n (n + 1)
        (by omega)).hom
  have hyx : y = x₁ := by
    dsimp only [y]
    rw [Category.assoc]
    exact hφf
  have hy : y ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
    rw [hyx, hx₁cycle]
  have hlift :
      S.X₁.liftCycles y (n + 2) hnext' hy =
        S.X₁.liftCycles x₁ (n + 2) hnext' hx₁cycle := by
    rw [← cancel_mono (S.X₁.iCycles (n + 1)),
      HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i]
    exact hyx
  have hlift' := hlift
  dsimp only [y] at hlift'
  simp only [CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom] at hlift'
  have hliftπ := congrArg
    (fun f => f ≫ S.X₁.homologyπ (n + 1)) hlift'
  have hliftπid :=
    (Category.assoc _ _ (𝟙 _)).symm.trans
      ((Category.comp_id _).trans hliftπ)
  have hcycles :
      HomologicalComplex.cyclesMap φ n =
        (S.X₁⟦(1 : ℤ)⟧).liftCycles (x₃ ≫ φ.f n) (n + 1) hnext
          (by rw [Category.assoc, φ.comm, reassoc_of% hx₃, zero_comp]) := by
    rw [← cancel_mono ((S.X₁⟦(1 : ℤ)⟧).iCycles n),
      HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i]
  have hshift :
      S.X₃.homologyπ n ≫
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
            φ n (n + 1) (by omega) =
        S.X₁.liftCycles x₁ (n + 2) hnext' (by
          exact hx₁cycle) ≫ S.X₁.homologyπ (n + 1) := by
    dsimp [CategoryTheory.Functor.shiftMap,
      CochainComplex.homologyFunctor_shift]
    rw [HomologicalComplex.homologyπ_naturality_assoc, hcycles,
      CochainComplex.liftCycles_shift_homologyπ_assoc
        S.X₁ (x₃ ≫ φ.f n) (n + 1) hnext _
        (n + 1) (by omega) (n + 2) hnext',
      Iso.inv_hom_id_app]
    dsimp [CochainComplex.homologyFunctor_shift]
    exact hliftπid
  rw [← cancel_epi (S.X₃.homologyπ n)]
  exact hδ.trans hshift.symm

end CategoryTheory.ShortComplex.ShortExact

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The native mapping-cone triangle connecting map induces the ordinary
short-exact-sequence connecting map after the actual cone-to-quotient map. -/
@[reassoc]
theorem mappingCone.shiftMap_eq_shortExact_δ
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (n n' : ℤ) (hnn' : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingCone.triangle S.f).mor₃ n n' (by omega) =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) n ≫
        hS.δ n n' hnn' := by
  let ν := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
  let ν' := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n'
  have h := CochainComplex.mappingCone.homologySequenceδ_triangleh hS n n' hnn'
  rw [CochainComplex.homologySequenceδ_quotient_mapTriangle_obj] at h
  have h' := congrArg
    (fun f : ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).obj
        (CochainComplex.mappingCone.triangleh S.f).obj₃ ⟶
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n').obj
        (CochainComplex.mappingCone.triangleh S.f).obj₁ =>
      ν.inv.app (CochainComplex.mappingCone S.f) ≫ f ≫ ν'.hom.app S.X₁) h
  simp only [ν, ν', CochainComplex.mappingCone.triangle, Category.assoc,
    CategoryTheory.Pretriangulated.Triangle.mk_obj₁,
    CategoryTheory.Pretriangulated.Triangle.mk_obj₃,
    CategoryTheory.Pretriangulated.Triangle.mk_mor₃, HomologicalComplex.homologyFunctor_obj,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id] at h'
  exact (Category.comp_id _).symm.trans h'

/-- Mapping an interval arrow through a functor does not change its cone
under the canonical presentation isomorphism. -/
@[simp]
theorem mappingCone.mapComposableArrowsObjMk₁Iso_hom
    {D : Type*} [Category D] (F : D ⥤ CochainComplex C ℤ)
    {X Y : D} (f : X ⟶ Y) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (F.mapComposableArrowsObjMk₁Iso f).hom = 𝟙 _ := by
  change mappingCone.map (F.map f) (F.map f) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp]) = _
  exact mappingCone.map_id (F.map f)

/-- The inverse canonical presentation of a mapped interval arrow
also induces the identity on its cone. -/
@[simp]
theorem mappingCone.mapComposableArrowsObjMk₁Iso_inv
    {D : Type*} [Category D] (F : D ⥤ CochainComplex C ℤ)
    {X Y : D} (f : X ⟶ Y) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (F.mapComposableArrowsObjMk₁Iso f).inv = 𝟙 _ := by
  change mappingCone.map (F.map f) (F.map f) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp]) = _
  exact mappingCone.map_id (F.map f)

/-- An isomorphism of the source gives an isomorphism between the
transported inclusion and the original short-exact inclusion. -/
def mappingCone.middleIsoArrow
    (S T : ShortComplex (CochainComplex C ℤ)) (a : S.X₁ ≅ T.X₂) :
    CategoryTheory.ComposableArrows.mk₁ (a.inv ≫ S.f) ≅
      CategoryTheory.ComposableArrows.mk₁ S.f :=
  CategoryTheory.ComposableArrows.isoMk₁ a.symm (Iso.refl _) (by
    change (a.inv ≫ S.f) ≫ 𝟙 S.X₂ = a.inv ≫ S.f
    exact Category.comp_id _)

/-- The cone isomorphism induced by transport of the inclusion's source. -/
def mappingCone.middleIsoCone
    (S T : ShortComplex (CochainComplex C ℤ)) (a : S.X₁ ≅ T.X₂) :
    CochainComplex.mappingCone (a.inv ≫ S.f) ≅ CochainComplex.mappingCone S.f :=
  (HomotopyCategory.composableArrowsFunctor C).mapIso (mappingCone.middleIsoArrow S T a)

/-- The source-transport cone isomorphism followed by the original triangle boundary
equals the transported triangle boundary followed by the shifted inverse
source isomorphism `a.inv⟦1⟧'`. -/
@[reassoc]
theorem mappingCone.middleIsoCone_triangle
    (S T : ShortComplex (CochainComplex C ℤ)) (a : S.X₁ ≅ T.X₂) :
    (mappingCone.middleIsoCone S T a).hom ≫ (mappingCone.triangle S.f).mor₃ =
      (mappingCone.triangle (a.inv ≫ S.f)).mor₃ ≫ a.inv⟦(1 : ℤ)⟧' := by
  let u := mappingCone.middleIsoArrow S T a
  let φ := mappingCone.triangleMap (a.inv ≫ S.f) S.f a.inv (𝟙 S.X₂)
    (CategoryTheory.ComposableArrows.naturality' u.hom 0 1)
  exact φ.comm₃.symm

/-- The cone-composition boundary is the connecting cochain followed by
the middle-stage isomorphism and cone inclusion. -/
theorem mappingCone.middleIsoCone_compTriangle
    (S T : ShortComplex (CochainComplex C ℤ)) (a : S.X₁ ≅ T.X₂) :
    (mappingCone.middleIsoCone S T a).inv ≫
        (CochainComplex.mappingConeCompTriangle T.f (a.inv ≫ S.f)).mor₃ =
      (mappingCone.triangle S.f).mor₃ ≫ (a.hom ≫ mappingCone.inr T.f)⟦(1 : ℤ)⟧' := by
  dsimp only [CochainComplex.mappingConeCompTriangle]
  change (mappingCone.middleIsoCone S T a).inv ≫
      ((mappingCone.triangle (a.inv ≫ S.f)).mor₃ ≫
        (mappingCone.inr T.f)⟦(1 : ℤ)⟧') = _
  apply (cancel_epi (mappingCone.middleIsoCone S T a).hom).1
  simp only [Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [mappingCone.middleIsoCone_triangle_assoc S T a]
  have ha := congrArg (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map
    a.inv_hom_id
  simp only [Functor.map_comp] at ha
  have hid := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map_id T.X₂
  rw [reassoc_of% ha, hid, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The cone-composition homology boundary is the short-exact connecting
morphism followed by the middle-stage isomorphism and cone inclusion. -/
@[reassoc]
theorem mappingCone.middleIsoCone_compTriangle_homology
    (S T : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (a : S.X₁ ≅ T.X₂) (n n' : ℤ) (hnn' : n + 1 = n') :
    HomologicalComplex.homologyMap (mappingCone.middleIsoCone S T a).inv n ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (CochainComplex.mappingConeCompTriangle T.f (a.inv ≫ S.f)).mor₃ n n'
            (by omega) =
      HomologicalComplex.homologyMap (mappingCone.descShortComplex S) n ≫
        hS.δ n n' hnn' ≫ HomologicalComplex.homologyMap a.hom n' ≫
          HomologicalComplex.homologyMap (mappingCone.inr T.f) n' := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  change (H.shift n).map (mappingCone.middleIsoCone S T a).inv ≫ H.shiftMap _ n n'
      (by omega) = _
  rw [← CategoryTheory.Functor.shiftMap_comp', mappingCone.middleIsoCone_compTriangle,
    CategoryTheory.Functor.shiftMap_comp, mappingCone.shiftMap_eq_shortExact_δ S hS n n' hnn']
  have hmap : (H.shift n').map (a.hom ≫ mappingCone.inr T.f) =
      HomologicalComplex.homologyMap (a.hom ≫ mappingCone.inr T.f) n' := rfl
  rw [hmap, HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]

end CochainComplex
