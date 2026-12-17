/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NatInjectiveResolutionModelMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Positive Ext classes on actual Nat product models

The existing cyclic Ext computation gives Ext¹(ℤ/6, ℤ/6) as the quotient by
sixfold multiples. Classes one, two and three are nonzero. Multiplication by
three sends class one to class three and kills class two.

For a native injective resolution of the coefficient group, these same classes
are represented in H¹ of the actual mapped Nat product-total model. The reader
is the existing mapped-resolution cycle quotient after the computed model Iso.
The model map is the actual native total map, and its reader square is derived
from model-map naturality and the existing resolution homology-map data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace MathlibExtTest.NatProductModelPositiveExtSix

abbrev C := AddCommGrpCat.{0}
abbrev cyclic : C := AddCommGrpCat.of (ZMod 6)

variable [HasExt.{0} C]

abbrev E := CategoryTheory.Abelian.Ext.{0} cyclic cyclic 1

/-- The existing cyclic Ext coordinate, with no new Ext construction. -/
abbrev cyclicExtEquiv := AddCommGrpCat.extOneZModEquivQuotient.{0} 6 (by decide) cyclic

abbrev cyclicClass (x : ZMod 6) : E := cyclicExtEquiv.symm (QuotientAddGroup.mk x)

theorem six_nsmul_zero (x : ZMod 6) : (6 : ℕ) • x = 0 := by
  simp only [nsmul_eq_mul, show (6 : ZMod 6) = 0 from by decide, zero_mul]

theorem six_range_eq_bot : (nsmulAddMonoidHom (α := ZMod 6) 6).range = ⊥ := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    change (6 : ℕ) • y = 0
    exact six_nsmul_zero y
  · exact bot_le

theorem cyclicClass_zero : cyclicClass 0 = 0 := by
  change cyclicExtEquiv.symm 0 = 0
  exact map_zero cyclicExtEquiv.symm

theorem cyclicClass_ne_zero (x : ZMod 6) (hx : x ≠ 0) : cyclicClass x ≠ 0 := by
  intro h
  have hq : (QuotientAddGroup.mk x :
      ZMod 6 ⧸ (nsmulAddMonoidHom (α := ZMod 6) 6).range) = 0 := by
    apply cyclicExtEquiv.symm.injective
    simpa only [cyclicClass, map_zero] using h
  have hm : x ∈ (nsmulAddMonoidHom (α := ZMod 6) 6).range :=
    (QuotientAddGroup.eq_zero_iff x).1 hq
  apply hx
  simpa only [six_range_eq_bot, AddSubgroup.mem_bot] using hm

abbrev triple : cyclic ⟶ cyclic :=
  AddCommGrpCat.ofHom (nsmulAddMonoidHom (α := ZMod 6) 3)

theorem triple_one : triple 1 = 3 := by decide
theorem triple_two : triple 2 = 0 := by decide

theorem cyclicClass_triple (x : ZMod 6) :
    (cyclicClass x).comp (CategoryTheory.Abelian.Ext.mk₀ triple) (add_zero 1) =
      cyclicClass (triple x) :=
  AddCommGrpCat.extOneZModEquivQuotient_naturality 6 (by decide) triple x

theorem cyclicClass_one_ne_zero : cyclicClass 1 ≠ 0 := cyclicClass_ne_zero 1 (by decide)
theorem cyclicClass_two_ne_zero : cyclicClass 2 ≠ 0 := cyclicClass_ne_zero 2 (by decide)
theorem cyclicClass_three_ne_zero : cyclicClass 3 ≠ 0 := cyclicClass_ne_zero 3 (by decide)

theorem cyclicClass_one_triple :
    (cyclicClass 1).comp (CategoryTheory.Abelian.Ext.mk₀ triple) (add_zero 1) =
      cyclicClass 3 := by
  rw [cyclicClass_triple, triple_one]

theorem cyclicClass_two_triple :
    (cyclicClass 2).comp (CategoryTheory.Abelian.Ext.mk₀ triple) (add_zero 1) = 0 := by
  rw [cyclicClass_triple, triple_two, cyclicClass_zero]

variable (J : InjectiveResolution cyclic)

abbrev homFunctor : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (Opposite.op cyclic)

abbrev mappedModel : CochainComplex AddCommGrpCat.{0} ℕ :=
  (homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (natOppositeTotal J.natProductModelBicomplex)

abbrev mappedModelIso : mappedModel J ≅ CategoryTheory.DerivedCoyoneda.mappedCocomplex
    cyclic J :=
  (homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso J.natProductModelIso

/-- The existing cycle/Ext homology presentation after the computed Nat-model Iso. -/
abbrev modelExtIso : (mappedModel J).homology 1 ≅ AddCommGrpCat.of E :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1).mapIso
      (mappedModelIso J) ≪≫
    (CategoryTheory.DerivedCoyoneda.homologyDataExt cyclic J 1).homologyIso

abbrev modelExtClass (a : E) : (mappedModel J).homology 1 := (modelExtIso J).inv a
abbrev modelClass (x : ZMod 6) : (mappedModel J).homology 1 := modelExtClass J (cyclicClass x)

theorem modelClass_readback (x : ZMod 6) :
    (modelExtIso J).hom (modelClass J x) = cyclicClass x := by
  change ((modelExtIso J).inv ≫ (modelExtIso J).hom) (cyclicClass x) = cyclicClass x
  rw [Iso.inv_hom_id, AddCommGrpCat.id_apply]

theorem modelClass_cyclic_readback (x : ZMod 6) :
    cyclicExtEquiv ((modelExtIso J).hom (modelClass J x)) = QuotientAddGroup.mk x := by
  rw [modelClass_readback]
  exact cyclicExtEquiv.apply_symm_apply _

theorem modelExtClass_original_cycle
    (c : CategoryTheory.DerivedCoyoneda.cocyclesObj cyclic J 1) :
    modelExtClass J (J.extMk c.val 2 rfl c.property) =
      HomologicalComplex.homologyMap
        ((homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map J.natProductModelIso.inv) 1
        (((CategoryTheory.DerivedCoyoneda.homologyDataExt cyclic J 1).cyclesIso.inv ≫
          (CategoryTheory.DerivedCoyoneda.mappedCocomplex cyclic J).homologyπ 1) c) := by
  let d := CategoryTheory.DerivedCoyoneda.homologyDataExt cyclic J 1
  have hd : d.homologyIso.inv (d.π c) =
      (d.cyclesIso.inv ≫
        (CategoryTheory.DerivedCoyoneda.mappedCocomplex cyclic J).homologyπ 1) c := by
    simpa only [AddCommGrpCat.comp_apply] using
      congrArg (fun f : CategoryTheory.DerivedCoyoneda.cocyclesObj cyclic J 1 ⟶
        (CategoryTheory.DerivedCoyoneda.mappedCocomplex cyclic J).homology 1 => f c)
        d.π_comp_homologyIso_inv
  change HomologicalComplex.homologyMap
      ((homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map J.natProductModelIso.inv) 1
      (d.homologyIso.inv (d.π c)) = _
  exact congrArg (fun z => HomologicalComplex.homologyMap
    ((homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map J.natProductModelIso.inv) 1 z) hd

theorem modelClass_has_original_cycle (x : ZMod 6) :
    ∃ c : CategoryTheory.DerivedCoyoneda.cocyclesObj cyclic J 1,
      J.extMk c.val 2 rfl c.property = cyclicClass x ∧
      modelClass J x = HomologicalComplex.homologyMap
        ((homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map J.natProductModelIso.inv) 1
        (((CategoryTheory.DerivedCoyoneda.homologyDataExt cyclic J 1).cyclesIso.inv ≫
          (CategoryTheory.DerivedCoyoneda.mappedCocomplex cyclic J).homologyπ 1) c) := by
  obtain ⟨f, hf, he⟩ := J.extMk_surjective (cyclicClass x) 2 rfl
  let c : CategoryTheory.DerivedCoyoneda.cocyclesObj cyclic J 1 :=
    ⟨f, by change f ≫ J.cocomplex.d 1 2 = 0; exact hf⟩
  refine ⟨c, he, ?_⟩
  change modelExtClass J (cyclicClass x) = _
  exact (congrArg (modelExtClass J) he).symm.trans (modelExtClass_original_cycle J c)

theorem modelClass_ne_zero (x : ZMod 6) (hx : x ≠ 0) : modelClass J x ≠ 0 := by
  intro h
  have he := congrArg (fun y => (modelExtIso J).hom y) h
  rw [modelClass_readback, (modelExtIso J).hom.hom.map_zero] at he
  exact cyclicClass_ne_zero x hx he

theorem modelClass_zero : modelClass J 0 = 0 := by
  rw [modelClass, modelExtClass, cyclicClass_zero, (modelExtIso J).inv.hom.map_zero]

def tripleHom : InjectiveResolution.Hom J J triple where
  hom := InjectiveResolution.desc triple J J
  ι_f_zero_comp_hom_f_zero :=
    HomologicalComplex.congr_hom (InjectiveResolution.desc_commutes triple J J) 0

abbrev modelTripleMap := J.natProductModelMap J (tripleHom J).hom

abbrev mappedTripleMap : mappedModel J ⟶ mappedModel J :=
  (homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map (modelTripleMap J)

/-- The square is earned from the actual model map and the existing resolution map data. -/
theorem modelExtIso_naturality :
    HomologicalComplex.homologyMap (mappedTripleMap J) 1 ≫ (modelExtIso J).hom =
      (modelExtIso J).hom ≫ (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple := by
  let Q := homFunctor.mapHomologicalComplex (ComplexShape.up ℕ)
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1
  let e := J.natProductModelIso
  let d := CategoryTheory.DerivedCoyoneda.homologyDataExt cyclic J 1
  let r := tripleHom J
  have h := congrArg (fun f : natOppositeTotal J.natProductModelBicomplex ⟶ J.cocomplex =>
      H.map (Q.map f))
    (J.natProductModelMap_comp_iso_hom J r.hom)
  have hm : H.map (Q.map (modelTripleMap J)) ≫ H.map (Q.map e.hom) =
      H.map (Q.map e.hom) ≫ H.map (Q.map r.hom) := by
    simpa only [Functor.map_comp] using h
  have hd := (CategoryTheory.DerivedCoyoneda.gammaMapData cyclic J 1 J r).homologyMap_comm
  change H.map (Q.map r.hom) ≫ d.homologyIso.hom =
    d.homologyIso.hom ≫ (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple at hd
  change H.map (Q.map (modelTripleMap J)) ≫ (H.map (Q.map e.hom) ≫ d.homologyIso.hom) =
    (H.map (Q.map e.hom) ≫ d.homologyIso.hom) ≫ _
  calc
    _ = (H.map (Q.map (modelTripleMap J)) ≫ H.map (Q.map e.hom)) ≫ d.homologyIso.hom :=
      (Category.assoc _ _ _).symm
    _ = (H.map (Q.map e.hom) ≫ H.map (Q.map r.hom)) ≫ d.homologyIso.hom := by rw [hm]
    _ = H.map (Q.map e.hom) ≫ (H.map (Q.map r.hom) ≫ d.homologyIso.hom) :=
      Category.assoc _ _ _
    _ = H.map (Q.map e.hom) ≫
        (d.homologyIso.hom ≫ (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple) :=
      by rw [hd]
    _ = _ := (Category.assoc _ _ _).symm

theorem extCoefficient_apply (a : E) :
    (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple a =
      a.comp (CategoryTheory.Abelian.Ext.mk₀ triple) (add_zero 1) := rfl

theorem modelClass_triple (x : ZMod 6) :
    HomologicalComplex.homologyMap (mappedTripleMap J) 1 (modelClass J x) =
      modelClass J (triple x) := by
  apply AddCommGrpCat.injective_of_mono (modelExtIso J).hom
  have h := congrArg (fun f : (mappedModel J).homology 1 ⟶ AddCommGrpCat.of E =>
      f (modelClass J x)) (modelExtIso_naturality J)
  have hm : (modelExtIso J).hom
      (HomologicalComplex.homologyMap (mappedTripleMap J) 1 (modelClass J x)) =
      (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple
        ((modelExtIso J).hom (modelClass J x)) := by
    simpa only [AddCommGrpCat.comp_apply] using h
  calc
    _ = (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple
        ((modelExtIso J).hom (modelClass J x)) := hm
    _ = (CategoryTheory.Abelian.extFunctorObj cyclic 1).map triple (cyclicClass x) :=
      by rw [modelClass_readback]
    _ = cyclicClass (triple x) := by rw [extCoefficient_apply, cyclicClass_triple]
    _ = _ := (modelClass_readback J (triple x)).symm

theorem modelClass_one_ne_zero : modelClass J 1 ≠ 0 := modelClass_ne_zero J 1 (by decide)
theorem modelClass_two_ne_zero : modelClass J 2 ≠ 0 := modelClass_ne_zero J 2 (by decide)
theorem modelClass_three_ne_zero : modelClass J 3 ≠ 0 := modelClass_ne_zero J 3 (by decide)

theorem modelClass_one_triple :
    HomologicalComplex.homologyMap (mappedTripleMap J) 1 (modelClass J 1) =
      modelClass J 3 := by
  rw [modelClass_triple, triple_one]

theorem modelClass_two_triple :
    HomologicalComplex.homologyMap (mappedTripleMap J) 1 (modelClass J 2) = 0 := by
  rw [modelClass_triple, triple_two, modelClass_zero]

theorem mappedTriple_homology_ne_zero :
    HomologicalComplex.homologyMap (mappedTripleMap J) 1 ≠ 0 := by
  intro h
  have hz : HomologicalComplex.homologyMap (mappedTripleMap J) 1 (modelClass J 1) = 0 :=
    by rw [h]
  rw [modelClass_one_triple] at hz
  exact modelClass_three_ne_zero J hz

theorem mappedTriple_homology_not_mono :
    ¬ Mono (HomologicalComplex.homologyMap (mappedTripleMap J) 1) := by
  intro h
  have hi : Function.Injective (HomologicalComplex.homologyMap (mappedTripleMap J) 1) :=
    @AddCommGrpCat.injective_of_mono _ _ _ h
  apply modelClass_two_ne_zero J
  apply hi
  rw [modelClass_two_triple,
    (HomologicalComplex.homologyMap (mappedTripleMap J) 1).hom.map_zero]

theorem mappedTriple_not_quasiIso : ¬ QuasiIso (mappedTripleMap J) := by
  intro h
  letI : QuasiIso (mappedTripleMap J) := h
  letI : IsIso (HomologicalComplex.homologyMap (mappedTripleMap J) 1) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap (mappedTripleMap J) 1).1 inferInstance
  exact mappedTriple_homology_not_mono J inferInstance

end MathlibExtTest.NatProductModelPositiveExtSix

end
