/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NatInjectiveResolutionTotal
public import MathlibExt.Algebra.Homology.TotalComplexSingle
public import Mathlib.CategoryTheory.Whiskering

/-!
# Maps between native Nat product-total resolution models

A map of native resolution complexes induces a map on the actual product
models by the native opposite functor, the componentwise-single functor and
the native total map. The existing single-total natural isomorphism and
unop counit identify this map with its original resolution-complex map.

Consequently compatible native resolution morphisms commute with the actual
product-model augmentations. Maps of resolutions of the same base object are
independent up to homotopy, without an upper term bound.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C}
variable (I : InjectiveResolution X) (J : InjectiveResolution Y)

/-- The actual native product-total map induced by a resolution-complex map. -/
abbrev natProductModelMap (f : I.cocomplex ⟶ J.cocomplex) :
    natOppositeTotal I.natProductModelBicomplex ⟶
      natOppositeTotal J.natProductModelBicomplex :=
  natOppositeTotalMap
    (singleMapBicomplexFunctorDownNat.map
      (((HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).inverse.map f).unop))

@[simp]
theorem natProductModelMap_id :
    I.natProductModelMap I (𝟙 I.cocomplex) =
      𝟙 (natOppositeTotal I.natProductModelBicomplex) := by
  simp only [natProductModelMap, Functor.map_id, unop_id, natOppositeTotalMap_id]

@[simp]
theorem natProductModelMap_comp (K : InjectiveResolution Z)
    (f : I.cocomplex ⟶ J.cocomplex) (g : J.cocomplex ⟶ K.cocomplex) :
    I.natProductModelMap K (f ≫ g) =
      I.natProductModelMap J f ≫ J.natProductModelMap K g := by
  simp only [natProductModelMap, Functor.map_comp, unop_comp, natOppositeTotalMap_comp]

/-- The computed native product-model isomorphism is natural in the actual complex map. -/
@[reassoc]
theorem natProductModelMap_comp_iso_hom (f : I.cocomplex ⟶ J.cocomplex) :
    I.natProductModelMap J f ≫ J.natProductModelIso.hom =
      I.natProductModelIso.hom ≫ f := by
  let U := HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)
  let E := singleMapTotalNatIsoDownNat (C := Cᵒᵖ)
  let eI := natOppositeTotalSingleIso I.natProductModelDualComplex
  let eJ := natOppositeTotalSingleIso J.natProductModelDualComplex
  let cI := U.counitIso.app I.cocomplex
  let cJ := U.counitIso.app J.cocomplex
  have hInv : eI.inv ≫ I.natProductModelMap J f =
      U.functor.map (U.inverse.map f) ≫ eJ.inv := by
    have h := (Functor.isoWhiskerRight (NatIso.op E.symm) U.functor).inv.naturality
      (U.inverse.map f)
    change U.functor.map (U.inverse.map f) ≫ eJ.inv =
      eI.inv ≫ I.natProductModelMap J f at h
    exact h.symm
  have h₀ : I.natProductModelMap J f ≫ eJ.hom =
      eI.hom ≫ U.functor.map (U.inverse.map f) := by
    apply (cancel_epi eI.inv).1
    calc
      eI.inv ≫ (I.natProductModelMap J f ≫ eJ.hom) =
          (eI.inv ≫ I.natProductModelMap J f) ≫ eJ.hom :=
        (Category.assoc _ _ _).symm
      _ = (U.functor.map (U.inverse.map f) ≫ eJ.inv) ≫ eJ.hom := by rw [hInv]
      _ = U.functor.map (U.inverse.map f) := by simp only [Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      _ = eI.inv ≫ (eI.hom ≫ U.functor.map (U.inverse.map f)) := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hCounit := U.counitIso.hom.naturality f
  change U.functor.map (U.inverse.map f) ≫ cJ.hom = cI.hom ≫ f at hCounit
  change I.natProductModelMap J f ≫ (eJ.hom ≫ cJ.hom) =
    (eI.hom ≫ cI.hom) ≫ f
  calc
    _ = (I.natProductModelMap J f ≫ eJ.hom) ≫ cJ.hom :=
      (Category.assoc _ _ _).symm
    _ = (eI.hom ≫ U.functor.map (U.inverse.map f)) ≫ cJ.hom := by rw [h₀]
    _ = eI.hom ≫ (U.functor.map (U.inverse.map f) ≫ cJ.hom) :=
      Category.assoc _ _ _
    _ = eI.hom ≫ (cI.hom ≫ f) := by rw [hCounit]
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual native model map has the conjugation characteristic of its computed isos. -/
theorem natProductModelMap_eq_conjugation (f : I.cocomplex ⟶ J.cocomplex) :
    I.natProductModelMap J f =
      (I.natProductModelIso.hom ≫ f) ≫ J.natProductModelIso.inv := by
  apply (cancel_mono J.natProductModelIso.hom).1
  calc
    _ = I.natProductModelIso.hom ≫ f := I.natProductModelMap_comp_iso_hom J f
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A native model map is a quasi-isomorphism exactly when the original complex map is. -/
theorem quasiIso_natProductModelMap_iff (f : I.cocomplex ⟶ J.cocomplex) :
    QuasiIso (I.natProductModelMap J f) ↔ QuasiIso f := by
  rw [I.natProductModelMap_eq_conjugation J f]
  exact (HomologicalComplex.quasiIso_iff_comp_right
    (I.natProductModelIso.hom ≫ f) J.natProductModelIso.inv).trans
      (HomologicalComplex.quasiIso_iff_comp_left I.natProductModelIso.hom f)

/-- A compatible native resolution morphism commutes with both actual augmentations. -/
@[reassoc]
theorem natProductModelAugmentation_naturality {f : X ⟶ Y} (r : Hom I J f) :
    I.natProductModelAugmentation ≫ I.natProductModelMap J r.hom =
      (CochainComplex.single₀ C).map f ≫ J.natProductModelAugmentation := by
  apply (cancel_mono J.natProductModelIso.hom).1
  calc
    _ = I.ι ≫ I.natProductModelIso.inv ≫
        (I.natProductModelMap J r.hom ≫ J.natProductModelIso.hom) := by
      simp only [natProductModelAugmentation, Category.assoc]
    _ = I.ι ≫ I.natProductModelIso.inv ≫ I.natProductModelIso.hom ≫ r.hom := by
      rw [I.natProductModelMap_comp_iso_hom J r.hom]
    _ = I.ι ≫ r.hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (CochainComplex.single₀ C).map f ≫ J.ι := Hom.ι_comp_hom r
    _ = _ := by
      simp only [natProductModelAugmentation, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]

/-- Two compatible native resolution morphisms induce homotopic actual model maps. -/
theorem natProductModelMap_homotopic {f : X ⟶ Y} (r s : Hom I J f) :
    Nonempty (Homotopy (I.natProductModelMap J r.hom)
      (I.natProductModelMap J s.hom)) := by
  rw [I.natProductModelMap_eq_conjugation J r.hom,
    I.natProductModelMap_eq_conjugation J s.hom]
  exact ⟨((descHomotopy f r.hom s.hom (Hom.ι_comp_hom r) (Hom.ι_comp_hom s)).compLeft
    I.natProductModelIso.hom).compRight J.natProductModelIso.inv⟩

/-- Isomorphic base objects give quasi-isomorphic actual product-model comparison maps. -/
theorem quasiIso_natProductModelMap_of_base_isIso {f : X ⟶ Y} [IsIso f]
    (r : Hom I J f) : QuasiIso (I.natProductModelMap J r.hom) := by
  have h : QuasiIso (I.ι ≫ r.hom) := by
    rw [Hom.ι_comp_hom r]
    infer_instance
  letI : QuasiIso (I.ι ≫ r.hom) := h
  have hr : QuasiIso r.hom := HomologicalComplex.quasiIso_of_comp_left I.ι r.hom
  exact (I.quasiIso_natProductModelMap_iff J r.hom).2 hr

/-- The native homotopy equivalence of resolutions transports to their actual model objects. -/
abbrev natProductModelHomotopyEquiv (I J : InjectiveResolution X) :
    HomotopyEquiv (natOppositeTotal I.natProductModelBicomplex)
      (natOppositeTotal J.natProductModelBicomplex) :=
  (HomotopyEquiv.ofIso I.natProductModelIso).trans
    ((homotopyEquiv I J).trans (HomotopyEquiv.ofIso J.natProductModelIso.symm))

/-- Its forward map is the actual native product-total map of the native comparison. -/
theorem natProductModelHomotopyEquiv_hom (I J : InjectiveResolution X) :
    (I.natProductModelHomotopyEquiv J).hom =
      I.natProductModelMap J (homotopyEquiv I J).hom := by
  rw [I.natProductModelMap_eq_conjugation J (homotopyEquiv I J).hom]
  dsimp only [natProductModelHomotopyEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
  simp only [Category.assoc]

end CategoryTheory.InjectiveResolution

end

