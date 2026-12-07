/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
public import MathlibExt.CategoryTheory.Tricategory.Duality.HEqSplit
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp

/-!
# Braided delooping `TricategoryData` — complete

For an ordinary braided monoidal category `C`, this module provides the canonical
`TricategoryData (BraidedDeloop C)` layer, with private implementation
infrastructure (`componentIso`, `singleObjLift`, `assocAlpha`, `leftAlpha`,
`rightAlpha`, end-map monoidality equations, and `singleObjEquiv`) and the public
instance `braidedDeloopTricategoryData`, plus narrow public object-level
projection API (`assoc₂`, `assoc₂Inv`, `lUnit₂`, `lUnit₂Inv`, `rUnit₂`,
`rUnit₂Inv`) and aggregate endpoint projections (`assocNat_src_eq`,
`assocNat_tgt_eq`, `lUnitNat_src_eq`, `lUnitNat_tgt_eq`, `rUnitInvNat_src_eq`,
`rUnitInvNat_tgt_eq`, `unitSrc_eq`) for downstream `LambdaRho`, `Mu`, and
`Pentagonator` modules. Hom naturality 3-cell projections over `assocNat`,
`lUnitNat`, and `rUnitInvNat` remain exposed as heterogeneous `HEq` bridges
(`assocNat_hom_heq`, `lUnitNat_hom_heq`, `rUnitInvNat_hom_heq`); downstream
ordinary hom equalities use `conj_eqToHom_iff_heq` with the seven aggregate
endpoint projections before `eq_of_heq`. Whole-Iso `HEq` bridges
(`assocNat_heq`, `lUnitNat_heq`, `rUnitInvNat_heq`) transport the entire
`assocNat`/`lUnitNat`/`rUnitInvNat` isomorphisms for
`squareTensorRight_heq'`/`squareTensorLeft_heq'` consumers, since
`TricategoryData.squareTensorRight/Left` consume the whole Iso and hom-only
`HEq` cannot instantiate the generic square transport. Public aggregate
pentagon bridges (`pentTgtNat_heq`, `pentSrcNat_heq`) preserve the generic
`pentTgtNat`/`pentSrcNat` spines with raw `assocNat`/`squareTensor` leaves
replaced by public normal forms for downstream `Pentagonator` naturality.

The three field-value definitions `assocEquiv`, `leftEquiv`, and `rightEquiv`
are public but `@[no_expose]`; their bodies stay hidden to prevent the private
`singleObjEquiv` implementation leaking, and downstream users should use the
public projection and `HEq` bridge lemmas rather than unfolding them.

No `TricategoryCells`, pentagonator, unit modifications beyond unit/counit,
final `Tricategory` instance, or counterexample claim appears here; those remain
out of scope for later layers.

Nonclaims: `TricategoryCells` and the final coherence axioms are left to later
layers.
-/

@[expose] public section

namespace CategoryTheory
namespace BraidedDeloop

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

open Category MonoidalCategory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

/-- Explicitly `C`-typed repackaging of a homwise component. -/
private def componentIso {A : Type*} [Bicategory A] {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (a b : A) (f : a ⟶ b) : (P.map f : C) ≅ (Q.map f : C) where
  hom := (α a b).hom.app f
  inv := (α a b).inv.app f
  hom_inv_id := (α a b).hom_inv_id_app f
  inv_hom_id := (α a b).inv_hom_id_app f

omit [BraidedCategory C] in
/-- Naturality of the repackaged component as a `C`-morphism equality. -/
private theorem componentIso_naturality {A : Type*} [Bicategory A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (a b : A) {f g : a ⟶ b} (η : f ⟶ g) :
    P.map₂ η ≫ (componentIso C α a b g).hom =
      (componentIso C α a b f).hom ≫ Q.map₂ η :=
  (α a b).hom.naturality η

omit [BraidedCategory C] in
/-- Private implementation infrastructure: single-object lift of a homwise
iso family to a strong transformation with unit components. -/
private def singleObjLift {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv) :
    Pseudofunctor.StrongTrans P Q where
  app _ := (𝟙_ C : C)
  naturality {a b} f :=
    (MonoidalCategory.rightUnitor (P.map f)) ≪≫
      componentIso C α a b f ≪≫ (MonoidalCategory.leftUnitor (Q.map f)).symm
  naturality_naturality {a b f g} η := by
    change MonoidalCategory.whiskerRight (P.map₂ η) (𝟙_ C : C) ≫
        (MonoidalCategory.rightUnitor (P.map g) ≪≫ componentIso C α a b g ≪≫
          (MonoidalCategory.leftUnitor (Q.map g)).symm).hom =
      (MonoidalCategory.rightUnitor (P.map f) ≪≫ componentIso C α a b f ≪≫
        (MonoidalCategory.leftUnitor (Q.map f)).symm).hom ≫
      MonoidalCategory.whiskerLeft (𝟙_ C : C) (Q.map₂ η)
    simp only [Iso.trans_hom, Iso.symm_hom]
    calc MonoidalCategory.whiskerRight (P.map₂ η) (𝟙_ C : C) ≫
            ((MonoidalCategory.rightUnitor (P.map g)).hom ≫
              (componentIso C α a b g).hom ≫
              (MonoidalCategory.leftUnitor (Q.map g)).inv)
        = (MonoidalCategory.rightUnitor (P.map f)).hom ≫ P.map₂ η ≫
            (componentIso C α a b g).hom ≫
            (MonoidalCategory.leftUnitor (Q.map g)).inv := by
          simpa only [Category.assoc] using
            congrArg (· ≫ ((componentIso C α a b g).hom ≫
              (MonoidalCategory.leftUnitor (Q.map g)).inv))
              (MonoidalCategory.rightUnitor_naturality (C := C) (P.map₂ η))
      _ = (MonoidalCategory.rightUnitor (P.map f)).hom ≫
            (componentIso C α a b f).hom ≫ Q.map₂ η ≫
            (MonoidalCategory.leftUnitor (Q.map g)).inv := by
          have hC := componentIso_naturality C α a b η
          simpa only [Category.assoc] using
            congrArg ((MonoidalCategory.rightUnitor (P.map f)).hom ≫ · ≫
              (MonoidalCategory.leftUnitor (Q.map g)).inv) hC
      _ = ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
            (componentIso C α a b f).hom ≫
            (MonoidalCategory.leftUnitor (Q.map f)).inv) ≫
              MonoidalCategory.whiskerLeft (𝟙_ C : C) (Q.map₂ η) := by
          have hL := MonoidalCategory.leftUnitor_inv_naturality (C := C) (Q.map₂ η)
          simpa only [Category.assoc] using
            congrArg ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
              (componentIso C α a b f).hom ≫ ·)
              hL
  naturality_id a := by
    change (MonoidalCategory.rightUnitor (P.map (𝟙 a)) ≪≫ componentIso C α a a (𝟙 a) ≪≫
          (MonoidalCategory.leftUnitor (Q.map (𝟙 a))).symm).hom ≫
        MonoidalCategory.whiskerLeft (𝟙_ C : C) (Q.mapId a).hom =
      MonoidalCategory.whiskerRight (P.mapId a).hom (𝟙_ C : C) ≫
        ((MonoidalCategory.leftUnitor (𝟙_ C : C)).hom ≫
          (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv)
    simp only [Iso.trans_hom, Iso.symm_hom]
    have hMove := MonoidalCategory.leftUnitor_inv_naturality (C := C)
      (X := Q.map (𝟙 a)) (Y := (𝟙_ C : C)) (Q.mapId a).hom
    calc ((MonoidalCategory.rightUnitor (P.map (𝟙 a))).hom ≫
            (componentIso C α a a (𝟙 a)).hom ≫
            (MonoidalCategory.leftUnitor (Q.map (𝟙 a))).inv) ≫
          MonoidalCategory.whiskerLeft (𝟙_ C : C) (Q.mapId a).hom
        = (MonoidalCategory.rightUnitor (P.map (𝟙 a))).hom ≫
            (componentIso C α a a (𝟙 a)).hom ≫
            ((Q.mapId a).hom ≫ (MonoidalCategory.leftUnitor (𝟙_ C : C)).inv) := by
          simpa only [Category.assoc] using
            congrArg ((MonoidalCategory.rightUnitor (P.map (𝟙 a))).hom ≫
              (componentIso C α a a (𝟙 a)).hom ≫ ·)
              hMove.symm
      _ = (MonoidalCategory.rightUnitor (P.map (𝟙 a))).hom ≫
            (P.mapId a).hom ≫ (MonoidalCategory.leftUnitor (𝟙_ C : C)).inv := by
          rw [hunit a]
          simp only [Category.assoc]
          rw [← Category.assoc (Q.mapId a).inv (Q.mapId a).hom _,
            Iso.inv_hom_id, Category.id_comp]
      _ = MonoidalCategory.whiskerRight (P.mapId a).hom (𝟙_ C : C) ≫
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom ≫
            (MonoidalCategory.leftUnitor (𝟙_ C : C)).inv := by
          have hR := MonoidalCategory.rightUnitor_naturality (C := C)
            (X := P.map (𝟙 a)) (Y := (𝟙_ C : C)) (P.mapId a).hom
          simpa only [Category.assoc] using congrArg (· ≫
            (MonoidalCategory.leftUnitor (𝟙_ C : C)).inv) hR.symm
      _ = MonoidalCategory.whiskerRight (P.mapId a).hom (𝟙_ C : C) ≫
            ((MonoidalCategory.leftUnitor (𝟙_ C : C)).hom ≫
              (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv) := by
          rw [MonoidalCategory.unitors_equal, MonoidalCategory.unitors_inv_equal]
  naturality_comp {a b c} f g := by
    have ha : a = c := Subsingleton.elim _ _
    have hb : b = c := Subsingleton.elim _ _
    subst a
    subst b
    change (MonoidalCategory.rightUnitor (C := C) (P.map (f ≫ g)) ≪≫
          componentIso C α c c (f ≫ g) ≪≫
          (MonoidalCategory.leftUnitor (C := C) (Q.map (f ≫ g))).symm).hom ≫
        MonoidalCategory.whiskerLeft (C := C) (𝟙_ C : C) (Q.mapComp f g).hom =
      MonoidalCategory.whiskerRight (C := C) (P.mapComp f g).hom (𝟙_ C : C) ≫
        ((MonoidalCategory.associator (C := C) (P.map f) (P.map g) (𝟙_ C : C)).hom ≫
          (MonoidalCategory.whiskerLeft (C := C) (P.map f)
            (MonoidalCategory.rightUnitor (C := C) (P.map g) ≪≫
              componentIso C α c c g ≪≫
              (MonoidalCategory.leftUnitor (C := C) (Q.map g)).symm).hom ≫
            ((MonoidalCategory.associator (C := C) (P.map f) (𝟙_ C : C) (Q.map g)).inv ≫
              (MonoidalCategory.whiskerRight (C := C)
                (MonoidalCategory.rightUnitor (C := C) (P.map f) ≪≫
                  componentIso C α c c f ≪≫
                  (MonoidalCategory.leftUnitor (C := C) (Q.map f)).symm).hom
                (Q.map g) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom))))
    simp only [Iso.trans_hom, Iso.symm_hom]
    have hMove := MonoidalCategory.leftUnitor_inv_naturality (C := C)
      (X := Q.map (f ≫ g)) (Y := Q.map f ⊗ Q.map g) (Q.mapComp f g).hom
    calc ((MonoidalCategory.rightUnitor (C := C) (P.map (f ≫ g))).hom ≫
            (componentIso C α c c (f ≫ g)).hom ≫
            (MonoidalCategory.leftUnitor (C := C) (Q.map (f ≫ g))).inv) ≫
          MonoidalCategory.whiskerLeft (C := C) (𝟙_ C : C) (Q.mapComp f g).hom
        = (MonoidalCategory.rightUnitor (C := C) (P.map (f ≫ g))).hom ≫
            (componentIso C α c c (f ≫ g)).hom ≫
            ((Q.mapComp f g).hom ≫
              (MonoidalCategory.leftUnitor (C := C) (Q.map f ⊗ Q.map g)).inv) := by
          simpa only [Category.assoc] using
            congrArg ((MonoidalCategory.rightUnitor (C := C) (P.map (f ≫ g))).hom ≫
              (componentIso C α c c (f ≫ g)).hom ≫ ·)
              hMove.symm
      _ = (MonoidalCategory.rightUnitor (C := C) (P.map (f ≫ g))).hom ≫
            (P.mapComp f g).hom ≫
              ((componentIso C α c c f).hom ⊗ₘ
                (componentIso C α c c g).hom) ≫
            (MonoidalCategory.leftUnitor (C := C) (Q.map f ⊗ Q.map g)).inv := by
          rw [htensor f g]
          simp only [Category.assoc]
          rw [← Category.assoc (Q.mapComp f g).inv (Q.mapComp f g).hom _,
            Iso.inv_hom_id, Category.id_comp]
      _ = MonoidalCategory.whiskerRight (C := C) (P.mapComp f g).hom (𝟙_ C : C) ≫
            (MonoidalCategory.rightUnitor (C := C) (P.map f ⊗ P.map g)).hom ≫
            ((componentIso C α c c f).hom ⊗ₘ
              (componentIso C α c c g).hom) ≫
            (MonoidalCategory.leftUnitor (C := C) (Q.map f ⊗ Q.map g)).inv := by
          have hR := MonoidalCategory.rightUnitor_naturality (C := C)
            (X := P.map (f ≫ g)) (Y := P.map f ⊗ P.map g) (P.mapComp f g).hom
          simpa only [Category.assoc] using
            congrArg (· ≫ (((componentIso C α c c f).hom ⊗ₘ
              (componentIso C α c c g).hom) ≫
              (MonoidalCategory.leftUnitor (C := C) (Q.map f ⊗ Q.map g)).inv))
              hR.symm
      _ = MonoidalCategory.whiskerRight (C := C) (P.mapComp f g).hom (𝟙_ C : C) ≫
            ((MonoidalCategory.associator (C := C)
              (P.map f) (P.map g) (𝟙_ C : C)).hom ≫
              (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                ((MonoidalCategory.rightUnitor (C := C) (P.map g)).hom ≫
                  (componentIso C α c c g).hom ≫
                  (MonoidalCategory.leftUnitor (C := C) (Q.map g)).inv) ≫
                ((MonoidalCategory.associator (C := C)
                  (P.map f) (𝟙_ C : C) (Q.map g)).inv ≫
                  (MonoidalCategory.whiskerRight (C := C)
                    ((MonoidalCategory.rightUnitor (C := C) (P.map f)).hom ≫
                      (componentIso C α c c f).hom ≫
                      (MonoidalCategory.leftUnitor (C := C) (Q.map f)).inv)
                    (Q.map g) ≫
                    (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                      (Q.map f) (Q.map g)).hom)))) := by
          congr 1
          rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
            MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
            MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
          have hBracket : (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                (MonoidalCategory.leftUnitor (C := C) (Q.map g)).inv) ≫
              (MonoidalCategory.associator (C := C) (P.map f) (𝟙_ C : C)
                (Q.map g)).inv ≫
              (MonoidalCategory.whiskerRight (C := C)
                (MonoidalCategory.rightUnitor (C := C) (P.map f)).hom
                (Q.map g)) = 𝟙 (P.map f ⊗ Q.map g) := by
            monoidal_coherence
          have hP1 : (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                (𝟙_ C : C)).hom ≫
              (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                (MonoidalCategory.rightUnitor (C := C) (P.map g)).hom) =
              (MonoidalCategory.rightUnitor (C := C)
                (P.map f ⊗ P.map g)).hom := by
            monoidal_coherence
          have hP2 : (MonoidalCategory.whiskerRight (C := C)
                (MonoidalCategory.leftUnitor (C := C) (Q.map f)).inv
                (Q.map g)) ≫
              (MonoidalCategory.associator (C := C) (𝟙_ C : C) (Q.map f)
                (Q.map g)).hom =
              (MonoidalCategory.leftUnitor (C := C)
                (Q.map f ⊗ Q.map g)).inv := by
            monoidal_coherence
          have hEx : (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                (componentIso C α c c g).hom) ≫
              (MonoidalCategory.whiskerRight (C := C)
                (componentIso C α c c f).hom (Q.map g)) =
              (MonoidalCategory.whiskerRight (C := C)
                (componentIso C α c c f).hom (P.map g)) ≫
              (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                (componentIso C α c c g).hom) :=
            MonoidalCategory.whisker_exchange _ _
          have e1 : (MonoidalCategory.rightUnitor (C := C)
                  (P.map f ⊗ P.map g)).hom ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (P.map g)) ≫
                (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.leftUnitor (C := C)
                  (Q.map f ⊗ Q.map g)).inv =
              (MonoidalCategory.rightUnitor (C := C)
                  (P.map f ⊗ P.map g)).hom ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (P.map g)) ≫
                (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom := by
              simpa only [Category.assoc] using
                congrArg ((MonoidalCategory.rightUnitor (C := C)
                    (P.map f ⊗ P.map g)).hom ≫
                  (MonoidalCategory.whiskerRight (C := C)
                    (componentIso C α c c f).hom (P.map g)) ≫
                  (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                    (componentIso C α c c g).hom) ≫ ·) hP2.symm
          have e2 : (MonoidalCategory.rightUnitor (C := C)
                  (P.map f ⊗ P.map g)).hom ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (P.map g)) ≫
                (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom =
            (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                  (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map g)).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (P.map g)) ≫
                (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom := by
              simpa only [Category.assoc] using
                congrArg (· ≫ ((MonoidalCategory.whiskerRight (C := C)
                    (componentIso C α c c f).hom (P.map g)) ≫
                  (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                    (componentIso C α c c g).hom) ≫
                  (MonoidalCategory.whiskerRight (C := C)
                    (MonoidalCategory.leftUnitor (C := C)
                      (Q.map f)).inv (Q.map g)) ≫
                  (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                    (Q.map f) (Q.map g)).hom)) hP1.symm
          have e3 : (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                  (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map g)).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (P.map g)) ≫
                (MonoidalCategory.whiskerLeft (C := C) (Q.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom =
            (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                  (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map g)).hom) ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (Q.map g)) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom := by
              simpa only [Category.assoc] using
                congrArg ((MonoidalCategory.associator (C := C) (P.map f)
                    (P.map g) (𝟙_ C : C)).hom ≫
                  (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                    (MonoidalCategory.rightUnitor (C := C)
                      (P.map g)).hom) ≫ · ≫
                  ((MonoidalCategory.whiskerRight (C := C)
                      (MonoidalCategory.leftUnitor (C := C)
                        (Q.map f)).inv (Q.map g)) ≫
                    (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                      (Q.map f) (Q.map g)).hom)) hEx.symm
          have e4 : (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                  (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map g)).hom) ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom (Q.map g)) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                  (Q.map f) (Q.map g)).hom =
            (MonoidalCategory.associator (C := C) (P.map f) (P.map g)
                  (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map g)).hom) ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (componentIso C α c c g).hom) ≫
                (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map g)).inv) ≫
                (MonoidalCategory.associator (C := C) (P.map f)
                  (𝟙_ C : C) (Q.map g)).inv ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.rightUnitor (C := C)
                    (P.map f)).hom (Q.map g)) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (componentIso C α c c f).hom
                  (Q.map g)) ≫
                (MonoidalCategory.whiskerRight (C := C)
                  (MonoidalCategory.leftUnitor (C := C)
                    (Q.map f)).inv (Q.map g)) ≫
                (MonoidalCategory.associator (C := C)
                  (𝟙_ C : C) (Q.map f)
                  (Q.map g)).hom := by
              simpa only [Category.assoc, Category.id_comp,
                Category.comp_id] using
                congrArg ((MonoidalCategory.associator (C := C) (P.map f)
                    (P.map g) (𝟙_ C : C)).hom ≫
                  (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                    (MonoidalCategory.rightUnitor (C := C)
                      (P.map g)).hom) ≫
                  (MonoidalCategory.whiskerLeft (C := C) (P.map f)
                    (componentIso C α c c g).hom) ≫ · ≫
                  ((MonoidalCategory.whiskerRight (C := C)
                      (componentIso C α c c f).hom (Q.map g)) ≫
                    (MonoidalCategory.whiskerRight (C := C)
                      (MonoidalCategory.leftUnitor (C := C)
                        (Q.map f)).inv (Q.map g)) ≫
                    (MonoidalCategory.associator (C := C) (𝟙_ C : C)
                      (Q.map f) (Q.map g)).hom)) hBracket.symm
          rw [e1, e2, e3, e4]

omit [BraidedCategory C] in
/-- Symmetric hom projection is the inverse component. -/
private theorem componentIso_symm_hom {A : Type*} [Bicategory A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (a b : A) (f : a ⟶ b) :
    (componentIso C (fun a b => (α a b).symm) a b f).hom =
      (componentIso C α a b f).inv := rfl

omit [BraidedCategory C] in
/-- Symmetric inv projection is the forward component. -/
private theorem componentIso_symm_inv {A : Type*} [Bicategory A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (a b : A) (f : a ⟶ b) :
    (componentIso C (fun a b => (α a b).symm) a b f).inv =
      (componentIso C α a b f).hom := rfl

omit [BraidedCategory C] in
/-- Inverse unit law from the forward unit law via short inverse lemmas. -/
private theorem inv_hunit {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (a : A) :
    (componentIso C (fun a b => (α a b).symm) a a (𝟙 a)).hom =
      (Q.mapId a).hom ≫ (P.mapId a).inv := by
  have h := hunit a
  have h1 : (componentIso C α a a (𝟙 a)).hom ≫ (Q.mapId a).hom =
      (P.mapId a).hom := by
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (Q.mapId a).hom =
      (componentIso C α a a (𝟙 a)).inv ≫ (P.mapId a).hom :=
    (Iso.inv_comp_eq (componentIso C α a a (𝟙 a)).symm).mp h1
  have hgoal : (componentIso C (fun a b => (α a b).symm) a a (𝟙 a)).hom =
      (componentIso C α a a (𝟙 a)).inv :=
    componentIso_symm_hom C α a a (𝟙 a)
  rw [hgoal]
  exact ((Iso.eq_comp_inv (P.mapId a).symm).mp h2).symm

omit [BraidedCategory C] in
/-- Inverse tensor law from the forward tensor law via short inverse lemmas. -/
private theorem inv_htensor {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (componentIso C (fun a b => (α a b).symm) a c (f ≫ g)).hom =
      (Q.mapComp f g).hom ≫
        ((componentIso C (fun a b => (α a b).symm) a b f).hom ⊗ₘ
          (componentIso C (fun a b => (α a b).symm) b c g).hom) ≫
        (P.mapComp f g).inv := by
  have h := htensor f g
  rw [componentIso_symm_hom, componentIso_symm_hom, componentIso_symm_hom]
  have h1 : (componentIso C α a c (f ≫ g)).hom ≫ (Q.mapComp f g).hom =
      (P.mapComp f g).hom ≫
        ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) := by
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (Q.mapComp f g).hom =
      (componentIso C α a c (f ≫ g)).inv ≫
        ((P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom)) :=
    (Iso.inv_comp_eq (componentIso C α a c (f ≫ g)).symm).mp h1
  have hs : (P.mapComp f g).hom ≫
        ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) =
      (((P.mapComp f g) ≪≫
        MonoidalCategory.tensorIso
          (componentIso C α a b f) (componentIso C α b c g)).hom) := by
    simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom]
  rw [hs] at h2
  have h3 := (Iso.eq_comp_inv
    (((P.mapComp f g) ≪≫
      MonoidalCategory.tensorIso
        (componentIso C α a b f) (componentIso C α b c g)).symm)).mp h2
  have hinv : ((((P.mapComp f g) ≪≫
      MonoidalCategory.tensorIso
        (componentIso C α a b f) (componentIso C α b c g)).symm).hom) =
      ((componentIso C α a b f).inv ⊗ₘ (componentIso C α b c g).inv) ≫
        (P.mapComp f g).inv := by
    simp only [Iso.symm_hom, Iso.trans_inv, MonoidalCategory.tensorIso_inv]
  rw [hinv] at h3
  simpa only [Category.assoc] using h3.symm

/-- Unit modification `𝟙 P ≅ Fwd ≫ Inv` via bicategorical right-unitors. -/
private def unitIso {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv) :
    (𝟙 P) ≅
      (singleObjLift C α hunit htensor ≫
        singleObjLift C (fun a b => (α a b).symm)
          (inv_hunit C α hunit) (inv_htensor C α htensor)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (ρ_ (𝟙_ C : C)).symm) (fun {a b} f => by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Pseudofunctor.StrongTrans.comp_app]
    dsimp only [singleObjLift, Iso.trans_hom, Iso.symm_hom,
      componentIso_symm_hom]
    have hMid : (MonoidalCategory.whiskerRight
          (MonoidalCategory.leftUnitor (Q.map f)).inv (𝟙_ C : C)) ≫
          (MonoidalCategory.associator (𝟙_ C : C) (Q.map f) (𝟙_ C : C)).hom ≫
          (MonoidalCategory.whiskerLeft (𝟙_ C : C)
            (MonoidalCategory.rightUnitor (Q.map f)).hom) =
        (MonoidalCategory.rightUnitor (Q.map f)).hom ≫
          (MonoidalCategory.leftUnitor (Q.map f)).inv := by
      monoidal_coherence
    have hRnat : (MonoidalCategory.whiskerRight
          (componentIso C α a b f).hom (𝟙_ C : C)) ≫
        (MonoidalCategory.rightUnitor (Q.map f)).hom =
      (MonoidalCategory.rightUnitor (P.map f)).hom ≫
        (componentIso C α a b f).hom :=
      MonoidalCategory.rightUnitor_naturality (C := C)
        (componentIso C α a b f).hom
    have hLnat : (MonoidalCategory.leftUnitor (Q.map f)).inv ≫
        (MonoidalCategory.whiskerLeft (𝟙_ C : C)
          (componentIso C α a b f).inv) =
      (componentIso C α a b f).inv ≫
        (MonoidalCategory.leftUnitor (P.map f)).inv :=
      (MonoidalCategory.leftUnitor_inv_naturality (C := C)
        (componentIso C α a b f).inv).symm
    calc (MonoidalCategory.whiskerLeft (P.map f)
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv) ≫
            (MonoidalCategory.associator (P.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
            (MonoidalCategory.whiskerRight
              ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
                (componentIso C α a b f).hom ≫
                (MonoidalCategory.leftUnitor (Q.map f)).inv) (𝟙_ C : C)) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (Q.map f) (𝟙_ C : C)).hom ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
                (componentIso C α a b f).inv ≫
                (MonoidalCategory.leftUnitor (P.map f)).inv)) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (P.map f)).inv
        = (MonoidalCategory.whiskerLeft (P.map f)
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv) ≫
            (MonoidalCategory.associator (P.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
            (MonoidalCategory.whiskerRight
              (MonoidalCategory.rightUnitor (P.map f)).hom (𝟙_ C : C)) ≫
            (MonoidalCategory.whiskerRight
              (componentIso C α a b f).hom (𝟙_ C : C)) ≫
            ((MonoidalCategory.whiskerRight
                (MonoidalCategory.leftUnitor (Q.map f)).inv (𝟙_ C : C)) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (Q.map f) (𝟙_ C : C)).hom ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (MonoidalCategory.rightUnitor (Q.map f)).hom)) ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              (componentIso C α a b f).inv) ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (P.map f)).inv := by
          simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
            MonoidalCategory.whiskerLeft_comp]
        _ = (MonoidalCategory.whiskerLeft (P.map f)
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv) ≫
            (MonoidalCategory.associator (P.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
            (MonoidalCategory.whiskerRight
              (MonoidalCategory.rightUnitor (P.map f)).hom (𝟙_ C : C)) ≫
            (MonoidalCategory.whiskerRight
              (componentIso C α a b f).hom (𝟙_ C : C)) ≫
            (MonoidalCategory.rightUnitor (Q.map f)).hom ≫
            (MonoidalCategory.leftUnitor (Q.map f)).inv ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              (componentIso C α a b f).inv) ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (P.map f)).inv := by
          simp only [Category.assoc, hMid]
        _ = (MonoidalCategory.whiskerLeft (P.map f)
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv) ≫
            (MonoidalCategory.associator (P.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
            (MonoidalCategory.whiskerRight
              (MonoidalCategory.rightUnitor (P.map f)).hom (𝟙_ C : C)) ≫
            ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
              (componentIso C α a b f).hom ≫
              (componentIso C α a b f).inv ≫
              (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (P.map f)).inv := by
          simp only [← Category.assoc, hRnat, hLnat]
        _ = ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
              (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
            (MonoidalCategory.whiskerRight
              (MonoidalCategory.rightUnitor (𝟙_ C : C)).inv (P.map f)) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          monoidal_coherence)

/-- Counit modification `Inv ≫ Fwd ≅ 𝟙 Q` via bicategorical right-unitors. -/
private def counitIso {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv) :
    (singleObjLift C (fun a b => (α a b).symm)
      (inv_hunit C α hunit) (inv_htensor C α htensor) ≫
      singleObjLift C α hunit htensor) ≅ (𝟙 Q) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (ρ_ (𝟙_ C : C))) (fun {a b} f => by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Pseudofunctor.StrongTrans.comp_app]
    dsimp only [singleObjLift, Iso.trans_hom, Iso.symm_hom,
      componentIso_symm_hom]
    have hMid : (MonoidalCategory.whiskerRight
          (MonoidalCategory.leftUnitor (P.map f)).inv (𝟙_ C : C)) ≫
          (MonoidalCategory.associator (𝟙_ C : C) (P.map f) (𝟙_ C : C)).hom ≫
          (MonoidalCategory.whiskerLeft (𝟙_ C : C)
            (MonoidalCategory.rightUnitor (P.map f)).hom) =
        (MonoidalCategory.rightUnitor (P.map f)).hom ≫
          (MonoidalCategory.leftUnitor (P.map f)).inv := by
      monoidal_coherence
    have hRnat : (MonoidalCategory.whiskerRight
          (componentIso C α a b f).inv (𝟙_ C : C)) ≫
        (MonoidalCategory.rightUnitor (P.map f)).hom =
      (MonoidalCategory.rightUnitor (Q.map f)).hom ≫
        (componentIso C α a b f).inv :=
      MonoidalCategory.rightUnitor_naturality (C := C)
        (componentIso C α a b f).inv
    have hLnat : (MonoidalCategory.leftUnitor (P.map f)).inv ≫
        (MonoidalCategory.whiskerLeft (𝟙_ C : C)
          (componentIso C α a b f).hom) =
      (componentIso C α a b f).hom ≫
        (MonoidalCategory.leftUnitor (Q.map f)).inv :=
      (MonoidalCategory.leftUnitor_inv_naturality (C := C)
        (componentIso C α a b f).hom).symm
    have hEq : ((MonoidalCategory.associator (Q.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
            (MonoidalCategory.whiskerRight
              ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
                (componentIso C α a b f).inv ≫
                (MonoidalCategory.leftUnitor (P.map f)).inv) (𝟙_ C : C)) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (P.map f) (𝟙_ C : C)).hom ≫
            (MonoidalCategory.whiskerLeft (𝟙_ C : C)
              ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
                (componentIso C α a b f).hom ≫
                (MonoidalCategory.leftUnitor (Q.map f)).inv)) ≫
            (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (Q.map f)).inv) ≫
            (MonoidalCategory.whiskerRight
              (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom (Q.map f)) =
          (MonoidalCategory.whiskerLeft (Q.map f)
            (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom) ≫
            ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
              (MonoidalCategory.leftUnitor (Q.map f)).inv) := by
      calc ((MonoidalCategory.associator (Q.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
              (MonoidalCategory.whiskerRight
                ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
                  (componentIso C α a b f).inv ≫
                  (MonoidalCategory.leftUnitor (P.map f)).inv) (𝟙_ C : C)) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (P.map f) (𝟙_ C : C)).hom ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
                  (componentIso C α a b f).hom ≫
                  (MonoidalCategory.leftUnitor (Q.map f)).inv)) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (Q.map f)).inv) ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom (Q.map f))
          = (MonoidalCategory.associator (Q.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (Q.map f)).hom (𝟙_ C : C)) ≫
              (MonoidalCategory.whiskerRight
                (componentIso C α a b f).inv (𝟙_ C : C)) ≫
              ((MonoidalCategory.whiskerRight
                  (MonoidalCategory.leftUnitor (P.map f)).inv (𝟙_ C : C)) ≫
                (MonoidalCategory.associator (𝟙_ C : C) (P.map f) (𝟙_ C : C)).hom ≫
                (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                  (MonoidalCategory.rightUnitor (P.map f)).hom)) ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (componentIso C α a b f).hom) ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (MonoidalCategory.leftUnitor (Q.map f)).inv) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (Q.map f)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom (Q.map f)) := by
            simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
              MonoidalCategory.whiskerLeft_comp]
          _ = (MonoidalCategory.associator (Q.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (Q.map f)).hom (𝟙_ C : C)) ≫
              (MonoidalCategory.whiskerRight
                (componentIso C α a b f).inv (𝟙_ C : C)) ≫
              ((MonoidalCategory.rightUnitor (P.map f)).hom ≫
                (MonoidalCategory.leftUnitor (P.map f)).inv) ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (componentIso C α a b f).hom) ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (MonoidalCategory.leftUnitor (Q.map f)).inv) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (Q.map f)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom (Q.map f)) := by
            simp only [Category.assoc, hMid]
          _ = (MonoidalCategory.associator (Q.map f) (𝟙_ C : C) (𝟙_ C : C)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (Q.map f)).hom (𝟙_ C : C)) ≫
              ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
                (componentIso C α a b f).inv ≫
                (componentIso C α a b f).hom ≫
                (MonoidalCategory.leftUnitor (Q.map f)).inv) ≫
              (MonoidalCategory.whiskerLeft (𝟙_ C : C)
                (MonoidalCategory.leftUnitor (Q.map f)).inv) ≫
              (MonoidalCategory.associator (𝟙_ C : C) (𝟙_ C : C) (Q.map f)).inv ≫
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom (Q.map f)) := by
            simp only [← Category.assoc, hRnat]
            simp only [Category.assoc, hLnat]
          _ = (MonoidalCategory.whiskerLeft (Q.map f)
              (MonoidalCategory.rightUnitor (𝟙_ C : C)).hom) ≫
              ((MonoidalCategory.rightUnitor (Q.map f)).hom ≫
                (MonoidalCategory.leftUnitor (Q.map f)).inv) := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            monoidal_coherence
    exact hEq.symm)

/-- Bicategorical equivalence packaging the forward and inverse lifts via unit/counit. -/
private def singleObjEquiv {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅ Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv) :
    Bicategory.Equivalence P Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (unitIso C α hunit htensor)
    (counitIso C α hunit htensor)

omit [BraidedCategory C] in
/-- The unit of `singleObjEquiv` evaluates to the chosen right-unitor
component. -/
private theorem singleObjEquiv_unit_app_heq
    {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅
      Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ
            (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv)
    (X : A) :
    HEq (Pseudofunctor.modIsoApp
      (singleObjEquiv C α hunit htensor).unit X)
      (MonoidalCategory.rightUnitor (𝟙_ C : C)).symm := by
  rfl

omit [BraidedCategory C] in
/-- The counit of `singleObjEquiv` evaluates to the chosen right-unitor
component. -/
private theorem singleObjEquiv_counit_app_heq
    {A : Type*} [Bicategory A] [Subsingleton A]
    {P Q : A ⥤ᵖ MonoidalSingleObj C}
    (α : ∀ a b, P.toPrelaxFunctor.mapFunctor a b ≅
      Q.toPrelaxFunctor.mapFunctor a b)
    (hunit : ∀ a, (componentIso C α a a (𝟙 a)).hom =
      (P.mapId a).hom ≫ (Q.mapId a).inv)
    (htensor : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      (componentIso C α a c (f ≫ g)).hom =
        (P.mapComp f g).hom ≫
          ((componentIso C α a b f).hom ⊗ₘ
            (componentIso C α b c g).hom) ≫
            (Q.mapComp f g).inv)
    (X : A) :
    HEq (Pseudofunctor.modIsoApp
      (singleObjEquiv C α hunit htensor).counit X)
      (MonoidalCategory.rightUnitor (𝟙_ C : C)) := by
  apply heq_iso_of_hom rfl rfl
  dsimp only [singleObjEquiv,
    Bicategory.Equivalence.mkOfAdjointifyCounit,
    Bicategory.adjointifyCounit, unitIso, counitIso,
    Pseudofunctor.modIsoApp, Bicategory.rightZigzag,
    bicategoricalComp]
  simp only [Bicategory.rightZigzag, bicategoricalComp,
    singleObjLift, CategoryTheory.instBicategoryMonoidalSingleObj,
    Pseudofunctor.StrongTrans.isoMk,
    BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.rightZigzagIso_hom,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.comp_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
    Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_comp,
    Category.assoc, Category.id_comp]
  let I : C := 𝟙_ C
  let inner : I ≅ I :=
    (MonoidalCategory.rightUnitor I).symm ≪≫
      (MonoidalCategory.tensorIso (Iso.refl I)
        (MonoidalCategory.rightUnitor I).symm ≪≫
          (MonoidalCategory.associator I I I).symm ≪≫
            MonoidalCategory.tensorIso
              (MonoidalCategory.rightUnitor I) (Iso.refl I)) ≪≫
        MonoidalCategory.leftUnitor I
  let whole : I ⊗ I ≅ I :=
    MonoidalCategory.tensorIso (Iso.refl I) inner ≪≫
      MonoidalCategory.rightUnitor I
  have hWhole : whole = MonoidalCategory.rightUnitor I := by
    dsimp only [whole, inner]
    apply Iso.ext
    monoidal_coherence
  let targetCat : Category C :=
    @Bicategory.homCategory (MonoidalSingleObj C)
      (CategoryTheory.instBicategoryMonoidalSingleObj C) (Q.obj X) (Q.obj X)
  let flat :
      @Quiver.Hom C (@Category.toCategoryStruct C targetCat).toQuiver
        (I ⊗ I) ((Pseudofunctor.StrongTrans.id Q).app X) :=
    MonoidalCategory.whiskerLeft I
        (MonoidalCategory.rightUnitor I).inv ≫
      MonoidalCategory.whiskerLeft I
          (MonoidalCategory.whiskerLeft I
            (MonoidalCategory.rightUnitor I).inv) ≫
        MonoidalCategory.whiskerLeft I
            (MonoidalCategory.associator I I I).inv ≫
          MonoidalCategory.whiskerLeft I
              (MonoidalCategory.whiskerRight
                (MonoidalCategory.rightUnitor I).hom I) ≫
            MonoidalCategory.whiskerLeft I
                (MonoidalCategory.leftUnitor I).hom ≫
              (MonoidalCategory.rightUnitor I).hom
  have hHomEq := congrArg Iso.hom hWhole
  have hLeft : HEq flat whole.hom := by
    set_option backward.isDefEq.respectTransparency false in
      simpa only [flat, I, whole, inner, Iso.trans_hom,
        Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
        MonoidalCategory.id_tensorHom,
        MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.tensorHom_id, Category.assoc] using
        (HEq.rfl : HEq whole.hom whole.hom)
  set_option backward.isDefEq.respectTransparency false in
    change HEq flat (MonoidalCategory.rightUnitor I).hom
  exact hLeft.trans (heq_of_eq hHomEq)

/-- Associator homwise family from Mathlib's monoidal associator. -/
private def assocAlpha (a b c d : BraidedDeloop C)
    (X Y : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    (TricategoryStruct.compL a b c d).toPrelaxFunctor.mapFunctor X Y ≅
      (TricategoryStruct.compR a b c d).toPrelaxFunctor.mapFunctor X Y :=
  NatIso.ofComponents
    (fun f => MonoidalCategory.associator f.1 f.2.1 f.2.2)
    (fun η => MonoidalCategory.associator_naturality η.1 η.2.1 η.2.2)

/-- Left-unitor homwise family from Mathlib's monoidal left unitor. -/
private def leftAlpha (a b : BraidedDeloop C) (X Y : (a ⟶ b)) :
    (TricategoryStruct.unitL a b).toPrelaxFunctor.mapFunctor X Y ≅
      (Pseudofunctor.id (a ⟶ b)).toPrelaxFunctor.mapFunctor X Y :=
  NatIso.ofComponents
    (fun f => MonoidalCategory.leftUnitor (C := C) f)
    (fun {f g} η => by
      dsimp only [TricategoryStruct.unitL, Bicategory.Prod.sectR,
        StrictlyUnitaryPseudofunctor.toPseudofunctor,
        Pseudofunctor.comp, Pseudofunctor.toPrelaxFunctor,
        PrelaxFunctor.comp, PrelaxFunctor.id, PrelaxFunctor.mapFunctor,
        PrelaxFunctorStruct.comp, PrelaxFunctorStruct.id,
        CategoryTheory.braidedDeloopTricategoryStruct,
        CategoryTheory.braidedComp, CategoryTheory.braidedComp_map₂,
        Pseudofunctor.id]
      change (𝟙 (𝟙_ C) ⊗ₘ η) ≫ (MonoidalCategory.leftUnitor (C := C) g).hom =
        (MonoidalCategory.leftUnitor (C := C) f).hom ≫ η
      simp only [MonoidalCategory.id_tensorHom]
      exact MonoidalCategory.leftUnitor_naturality (C := C) η)

/-- Right-unitor homwise family from Mathlib's monoidal right unitor. -/
private def rightAlpha (a b : BraidedDeloop C) (X Y : (a ⟶ b)) :
    (TricategoryStruct.unitR a b).toPrelaxFunctor.mapFunctor X Y ≅
      (Pseudofunctor.id (a ⟶ b)).toPrelaxFunctor.mapFunctor X Y :=
  NatIso.ofComponents
    (fun f => MonoidalCategory.rightUnitor (C := C) f)
    (fun {f g} η => by
      dsimp only [TricategoryStruct.unitR, Bicategory.Prod.sectL,
        StrictlyUnitaryPseudofunctor.toPseudofunctor,
        Pseudofunctor.comp, Pseudofunctor.toPrelaxFunctor,
        PrelaxFunctor.comp, PrelaxFunctor.id, PrelaxFunctor.mapFunctor,
        PrelaxFunctorStruct.comp, PrelaxFunctorStruct.id,
        CategoryTheory.braidedDeloopTricategoryStruct,
        CategoryTheory.braidedComp, CategoryTheory.braidedComp_map₂,
        Pseudofunctor.id]
      change (η ⊗ₘ 𝟙 (𝟙_ C)) ≫ (MonoidalCategory.rightUnitor (C := C) g).hom =
        (MonoidalCategory.rightUnitor (C := C) f).hom ≫ η
      simp only [MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality (C := C) η)

/-- Composition `mapId` hom projection is the left unitor at the unit. -/
private theorem braidedComp_mapId_hom {a b c : BraidedDeloop C}
    (p : (a ⟶ b) × (b ⟶ c)) :
    ((CategoryTheory.braidedComp C).mapId p).hom =
      (MonoidalCategory.leftUnitor (𝟙_ C : C)).hom := rfl

/-- Composition `mapId` inv projection is the inverse left unitor at the unit. -/
private theorem braidedComp_mapId_inv {a b c : BraidedDeloop C}
    (p : (a ⟶ b) × (b ⟶ c)) :
    ((CategoryTheory.braidedComp C).mapId p).inv =
      (MonoidalCategory.leftUnitor (𝟙_ C : C)).inv := rfl

/-- `compL` unfolds to its explicit composite (safe equality rewrite). -/
private theorem compL_eq (a b c d : BraidedDeloop C) :
    TricategoryStruct.compL a b c d =
      (Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
        (((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)))) := rfl

/-- `compR` unfolds to its explicit composite (safe equality rewrite). -/
private theorem compR_eq (a b c d : BraidedDeloop C) :
    TricategoryStruct.compR a b c d =
      ((Pseudofunctor.prodMap
        (Pseudofunctor.id (a ⟶ b))
        (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d))).comp
        (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d))) := rfl

/-- `compL` `mapId` unfolds one level (safe projection rewrite, keeps bare `compL` folded). -/
private theorem compL_mapId_eq (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    (TricategoryStruct.compL a b c d).mapId X =
      (((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).comp
        (((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d))))).mapId X) := rfl

/-- `compR` `mapId` unfolds one level (safe projection rewrite, keeps bare `compR` folded). -/
private theorem compR_mapId_eq (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    (TricategoryStruct.compR a b c d).mapId X =
      ((((Pseudofunctor.prodMap
        (Pseudofunctor.id (a ⟶ b))
        (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d))).comp
        (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)))).mapId X) := rfl

/-- `compR` `mapComp` unfolds one level (safe projection rewrite, keeps bare `compR` folded). -/
private theorem compR_mapComp_eq (a b c d : BraidedDeloop C)
    {X Y Z : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (TricategoryStruct.compR a b c d).mapComp f g =
      ((((Pseudofunctor.prodMap
        (Pseudofunctor.id (a ⟶ b))
        (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d))).comp
        (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)))).mapComp f g) := rfl

/-- `compL` `mapId` hom component, folded LHS (safe simp rule, keeps bare `compL` folded). -/
private theorem compL_mapId_hom_component (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    ((TricategoryStruct.compL a b c d).mapId X).hom =
      (((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)))).map₂
        ((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).mapId X).hom ≫
        ((((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)))).mapId
        ((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).obj X)).hom := rfl

/-- `compL` `mapId` inv component, folded LHS (safe simp rule, keeps bare `compL` folded). -/
private theorem compL_mapId_inv_component (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    ((TricategoryStruct.compL a b c d).mapId X).inv =
      ((((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)))).mapId
        ((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).obj X)).inv ≫
        (((Pseudofunctor.prodMap
          (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c))
          (Pseudofunctor.id (c ⟶ d))).comp
          (TricategoryStruct.comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)))).map₂
        ((Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)).mapId X).inv := rfl

/-- `compR` `mapId` hom component, folded LHS (safe simp rule, keeps bare `compR` folded). -/
private theorem compR_mapId_hom_component (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    ((TricategoryStruct.compR a b c d).mapId X).hom =
      (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).mapId X).hom ≫
        ((TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).mapId
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).obj X)).hom := rfl

/-- `compR` `mapId` inv component, folded LHS (safe simp rule, keeps bare `compR` folded). -/
private theorem compR_mapId_inv_component (a b c d : BraidedDeloop C)
    (X : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    ((TricategoryStruct.compR a b c d).mapId X).inv =
      ((TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).mapId
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).obj X)).inv ≫
        (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).mapId X).inv := rfl

/-- `compR` `mapComp` hom component, folded LHS (safe simp rule, keeps bare `compR` folded). -/
private theorem compR_mapComp_hom_component (a b c d : BraidedDeloop C)
    {X Y Z : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.compR a b c d).mapComp f g).hom =
      (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).mapComp f g).hom ≫
        ((TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).mapComp
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).map f)
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).map g)).hom := rfl

/-- `compR` `mapComp` inv component, folded LHS (safe simp rule, keeps bare `compR` folded). -/
private theorem compR_mapComp_inv_component (a b c d : BraidedDeloop C)
    {X Y Z : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.compR a b c d).mapComp f g).inv =
      ((TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).mapComp
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).map f)
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).map g)).inv ≫
        (TricategoryStruct.comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (((Pseudofunctor.prodMap
          (Pseudofunctor.id (a ⟶ b))
          (TricategoryStruct.comp' : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)))).mapComp f g).inv := rfl

/-- `comp'` mapComp inv agrees with `braidedComp` (rfl projection). -/
private theorem comp_mapComp_inv_eq (p q r : BraidedDeloop C)
    {X Y Z : (p ⟶ q) × (q ⟶ r)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.comp' (a := p) (b := q) (c := r)).mapComp f g).inv =
      ((CategoryTheory.braidedComp C).mapComp f g).inv := rfl

/-- `comp'` map₂ agrees with `braidedComp` (rfl projection). -/
private theorem comp_map₂_eq (p q r : BraidedDeloop C)
    {X Y : (p ⟶ q) × (q ⟶ r)} {f g : X ⟶ Y} (η : f ⟶ g) :
    (TricategoryStruct.comp' (a := p) (b := q) (c := r)).map₂ η =
      (CategoryTheory.braidedComp C).map₂ η := rfl

/-- `comp'` map agrees with `braidedComp` (rfl projection). -/
private theorem comp_map_eq (p q r : BraidedDeloop C)
    {X Y : (p ⟶ q) × (q ⟶ r)} (f : X ⟶ Y) :
    (TricategoryStruct.comp' (a := p) (b := q) (c := r)).map f =
      (CategoryTheory.braidedComp C).map f := rfl

/-- `comp'` mapId hom agrees with `braidedComp` (rfl projection). -/
private theorem comp_mapId_hom_eq (p q r : BraidedDeloop C)
    (X : (p ⟶ q) × (q ⟶ r)) :
    ((TricategoryStruct.comp' (a := p) (b := q) (c := r)).mapId X).hom =
      ((CategoryTheory.braidedComp C).mapId X).hom := rfl

/-- `comp'` mapId inv agrees with `braidedComp` (rfl projection). -/
private theorem comp_mapId_inv_eq (p q r : BraidedDeloop C)
    (X : (p ⟶ q) × (q ⟶ r)) :
    ((TricategoryStruct.comp' (a := p) (b := q) (c := r)).mapId X).inv =
      ((CategoryTheory.braidedComp C).mapId X).inv := rfl

/-- Compositor of a composite pseudofunctor (hom component). -/
private theorem comp_mapId_hom_component {A₁ : Type*} [Bicategory A₁]
    {B₁ : Type*} [Bicategory B₁] {C₁ : Type*} [Bicategory C₁]
    (F : A₁ ⥤ᵖ B₁) (G : B₁ ⥤ᵖ C₁) (a : A₁) :
    ((F.comp G).mapId a).hom =
      G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := rfl

/-- Inverse compositor of a composite pseudofunctor (inv component). -/
private theorem comp_mapId_inv_component {A₁ : Type*} [Bicategory A₁]
    {B₁ : Type*} [Bicategory B₁] {C₁ : Type*} [Bicategory C₁]
    (F : A₁ ⥤ᵖ B₁) (G : B₁ ⥤ᵖ C₁) (a : A₁) :
    ((F.comp G).mapId a).inv =
      (G.mapId (F.obj a)).inv ≫ G.map₂ (F.mapId a).inv := rfl

/-- Identity pseudofunctor object reduces to the underlying object (rfl). -/
private theorem id_obj_proj {A : Type*} [Bicategory A] (X : A) :
    (Pseudofunctor.id A).obj X = X := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem compR_mapComp_inv_direct (a b c d : BraidedDeloop C)
    {X Y Z : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.compR a b c d).mapComp f g).inv =
      (show (TricategoryStruct.compR a b c d).map f ≫
          (TricategoryStruct.compR a b c d).map g ⟶
          (TricategoryStruct.compR a b c d).map (f ≫ g) from
        ((TricategoryStruct.comp' :
            ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).mapComp
          (Prod.mkHom f.1
            ((TricategoryStruct.comp' :
              ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)).map
                (Prod.mkHom f.2.1 f.2.2 : X.2 ⟶ Y.2)))
          (Prod.mkHom g.1
            ((TricategoryStruct.comp' :
              ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)).map
                (Prod.mkHom g.2.1 g.2.2 : Y.2 ⟶ Z.2)))).inv ≫
        (TricategoryStruct.comp' :
          ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
          (Prod.mkHom
            (𝟙 (f.1 ≫ g.1))
            (((TricategoryStruct.comp' :
              ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d)).mapComp
                (Prod.mkHom f.2.1 f.2.2 : X.2 ⟶ Y.2)
                (Prod.mkHom g.2.1 g.2.2 : Y.2 ⟶ Z.2)).inv))) := by
  rfl

private theorem braidedComp_mapComp_inv_explicit {a b c : BraidedDeloop C}
    {X Y Z : (a ⟶ b) × (b ⟶ c)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((CategoryTheory.braidedComp C).mapComp f g).inv =
      (CategoryTheory.middleFourIso C f.1 g.1 f.2 g.2).inv := rfl

private theorem tensorμ_reverseBraiding (X₁ X₂ Y₁ Y₂ : C) :
    @MonoidalCategory.tensorμ C _ _ (CategoryTheory.reverseBraiding C)
      X₁ X₂ Y₁ Y₂ = MonoidalCategory.tensorδ X₁ Y₁ X₂ Y₂ := rfl

/-- Associator unit law for the braided delooping. -/
private theorem assocHUnit (a b c d : BraidedDeloop C)
    (T : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d) :
    (componentIso C (assocAlpha C a b c d) T T (𝟙 T)).hom =
      ((TricategoryStruct.compL a b c d).mapId T).hom ≫
        ((TricategoryStruct.compR a b c d).mapId T).inv := by
  simp only [componentIso, assocAlpha, compL_mapId_hom_component,
    compR_mapId_inv_component, comp_mapId_hom_component,
    comp_map₂_eq, comp_map_eq, comp_mapId_hom_eq, comp_mapId_inv_eq,
    braidedComp_mapId_hom, braidedComp_mapId_inv,
    CategoryTheory.braidedComp_map, CategoryTheory.braidedComp_map₂,
    Pseudofunctor.prodMap_mapId_hom, Pseudofunctor.prodMap_mapId_inv,
    Pseudofunctor.unassoc_mapId_hom',
    Pseudofunctor.id_mapId_hom, Pseudofunctor.id_mapId_inv,
    Pseudofunctor.prodMap_map,
    Pseudofunctor.unassoc_map_component,
    Pseudofunctor.id_map, PrelaxFunctor.map₂_id, Bicategory.Prod.id_eq]
  dsimp only [CategoryTheory.NatIso.ofComponents, id_obj_proj]
  monoidal_coherence

/-- Associator tensor law for the braided delooping. -/
private theorem assocHTensor (a b c d : BraidedDeloop C)
    {X Y Z : TricategoryStruct.Hom₃ (BraidedDeloop C) a b c d}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (componentIso C (assocAlpha C a b c d) X Z (f ≫ g)).hom =
      ((TricategoryStruct.compL a b c d).mapComp f g).hom ≫
        ((componentIso C (assocAlpha C a b c d) X Y f).hom ⊗ₘ
          (componentIso C (assocAlpha C a b c d) Y Z g).hom) ≫
        ((TricategoryStruct.compR a b c d).mapComp f g).inv := by
  apply (Iso.inv_comp_eq ((TricategoryStruct.compL a b c d).mapComp f g)).mp
  set_option backward.isDefEq.respectTransparency false in
    simp only [componentIso, assocAlpha,
      TricategoryStruct.compL_mapComp_inv_component,
      compR_mapComp_inv_direct, comp_mapComp_inv_eq,
      comp_map₂_eq, comp_map_eq,
      CategoryTheory.braidedComp_map, CategoryTheory.braidedComp_map₂,
      braidedComp_mapComp_inv_explicit,
      CategoryTheory.middleFourIso_inv,
      CategoryTheory.NatIso.ofComponents,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      Category.assoc,
      Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd]
  have hAssoc := @MonoidalCategory.associator_monoidal C _ _
    (CategoryTheory.reverseBraiding C)
    f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2
  simp only [tensorμ_reverseBraiding] at hAssoc
  exact hAssoc

/-- `unitL` `mapId` unfolds one level to the braided form (safe rewrite, keeps `unitL` folded). -/
private theorem unitL_mapId_hom_component (a b : BraidedDeloop C) (X : a ⟶ b) :
    ((TricategoryStruct.unitL a b).mapId X).hom =
      (CategoryTheory.braidedComp C).map₂
        ((((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor).mapId X).hom) ≫
        ((CategoryTheory.braidedComp C).mapId
          (((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor).obj X)).hom := rfl

/-- `sectR` object projection (rfl). -/
private theorem sectR_obj_eq (a b : BraidedDeloop C) (X : a ⟶ b) :
    (((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor).obj X) = (𝟙 a, X) := rfl

/-- `sectR` `mapId` hom is the identity (rfl). -/
private theorem sectR_mapId_hom_eq (a b : BraidedDeloop C) (X : a ⟶ b) :
    ((((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor).mapId X).hom) = 𝟙 _ := rfl

/-- `braidedComp` `map₂` on the `sectR` `mapId` is the identity. -/
private theorem braidedComp_map₂_sectR_mapId (a b : BraidedDeloop C) (X : a ⟶ b) :
    (CategoryTheory.braidedComp C).map₂
        ((((Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor).mapId X).hom) =
      𝟙 _ := by
  rw [sectR_mapId_hom_eq]
  exact ((CategoryTheory.braidedComp C).toPrelaxFunctor.map₂_id _)

/-- Left-unitor unit law for the braided delooping. -/
private theorem leftHUnit (a b : BraidedDeloop C) (X : a ⟶ b) :
    (componentIso C (leftAlpha C a b) X X (𝟙 X)).hom =
      ((TricategoryStruct.unitL a b).mapId X).hom ≫
        ((Pseudofunctor.id (a ⟶ b)).mapId X).inv := by
  rw [unitL_mapId_hom_component, braidedComp_map₂_sectR_mapId,
    sectR_obj_eq, braidedComp_mapId_hom,
    Pseudofunctor.id_mapId_inv]
  simp only [componentIso, leftAlpha]
  dsimp only [CategoryTheory.NatIso.ofComponents]
  monoidal_coherence

/-- `unitL` `mapComp` inv in ambient `C` form (safe rewrite, keeps `unitL` folded). -/
private theorem unitL_mapComp_inv_ambient (a b : BraidedDeloop C)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.unitL a b).mapComp f g).inv =
      (MonoidalCategory.tensorδ (𝟙_ C : C) (𝟙_ C : C) f g) ≫
      ((MonoidalCategory.rightUnitor (𝟙_ C : C)).hom ⊗ₘ 𝟙 _) := rfl

omit [BraidedCategory C] in
/-- Hom composition in the delooping is the tensor product (rfl). -/
private theorem hom_comp_eq_tensor (a b : BraidedDeloop C)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = (f ⊗ g) := rfl

/-- Left-unitor tensor law for the braided delooping. -/
private theorem leftHTensor (a b : BraidedDeloop C)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (componentIso C (leftAlpha C a b) X Z (f ≫ g)).hom =
      ((TricategoryStruct.unitL a b).mapComp f g).hom ≫
        ((componentIso C (leftAlpha C a b) X Y f).hom ⊗ₘ
          (componentIso C (leftAlpha C a b) Y Z g).hom) ≫
        ((Pseudofunctor.id (a ⟶ b)).mapComp f g).inv := by
  apply (Iso.inv_comp_eq ((TricategoryStruct.unitL a b).mapComp f g)).mp
  simp only [componentIso, leftAlpha,
    unitL_mapComp_inv_ambient,
    CategoryTheory.NatIso.ofComponents,
    Pseudofunctor.id_mapComp_inv]
  have hLeft := @MonoidalCategory.leftUnitor_monoidal C _ _
    (CategoryTheory.reverseBraiding C) f g
  simp only [tensorμ_reverseBraiding] at hLeft
  simp only [MonoidalCategory.tensorδ] at hLeft ⊢
  rw [CategoryTheory.braiding_inv_tensorUnit_left] at hLeft ⊢
  rw [MonoidalCategory.unitors_equal] at hLeft
  simp only [MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight] at hLeft
  simp only [MonoidalCategory.tensorHom_id,
    MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc, Category.comp_id, Pseudofunctor.id_map,
      hom_comp_eq_tensor] at hLeft ⊢
  exact hLeft.symm

/-- `unitR` `mapId` unfolds one level to the braided form (safe rewrite, keeps `unitR` folded). -/
private theorem unitR_mapId_hom_component (a b : BraidedDeloop C) (X : a ⟶ b) :
    ((TricategoryStruct.unitR a b).mapId X).hom =
      (CategoryTheory.braidedComp C).map₂
        ((((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor).mapId X).hom) ≫
        ((CategoryTheory.braidedComp C).mapId
          (((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor).obj X)).hom := rfl

/-- `sectL` object projection (rfl). -/
private theorem sectL_obj_eq (a b : BraidedDeloop C) (X : a ⟶ b) :
    (((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor).obj X) = (X, 𝟙 b) := rfl

/-- `sectL` `mapId` hom is the identity (rfl). -/
private theorem sectL_mapId_hom_eq (a b : BraidedDeloop C) (X : a ⟶ b) :
    ((((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor).mapId X).hom) = 𝟙 _ := rfl

/-- `braidedComp` `map₂` on the `sectL` `mapId` is the identity. -/
private theorem braidedComp_map₂_sectL_mapId (a b : BraidedDeloop C) (X : a ⟶ b) :
    (CategoryTheory.braidedComp C).map₂
        ((((Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor).mapId X).hom) =
      𝟙 _ := by
  rw [sectL_mapId_hom_eq]
  exact ((CategoryTheory.braidedComp C).toPrelaxFunctor.map₂_id _)

/-- Right-unitor unit law for the braided delooping. -/
private theorem rightHUnit (a b : BraidedDeloop C) (X : a ⟶ b) :
    (componentIso C (rightAlpha C a b) X X (𝟙 X)).hom =
      ((TricategoryStruct.unitR a b).mapId X).hom ≫
        ((Pseudofunctor.id (a ⟶ b)).mapId X).inv := by
  rw [unitR_mapId_hom_component, braidedComp_map₂_sectL_mapId,
    sectL_obj_eq, braidedComp_mapId_hom,
    Pseudofunctor.id_mapId_inv]
  simp only [componentIso, rightAlpha]
  dsimp only [CategoryTheory.NatIso.ofComponents]
  monoidal_coherence

/-- `unitR` `mapComp` inv in ambient `C` form (safe rewrite, keeps `unitR` folded). -/
private theorem unitR_mapComp_inv_ambient (a b : BraidedDeloop C)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((TricategoryStruct.unitR a b).mapComp f g).inv =
      (MonoidalCategory.tensorδ f g (𝟙_ C : C) (𝟙_ C : C)) ≫
      ((𝟙 _ ⊗ₘ (MonoidalCategory.leftUnitor (𝟙_ C : C)).hom)) := rfl

/-- `unitR` object projection is the underlying 1-cell (rfl). -/
private theorem unitR_obj_eq (a b : BraidedDeloop C) (X : a ⟶ b) :
    (TricategoryStruct.unitR a b).obj X = X := rfl

/-- `unitR` map projection tensors with the unit (rfl). -/
private theorem unitR_map_eq (a b : BraidedDeloop C) {X Y : a ⟶ b} (f : X ⟶ Y) :
    (TricategoryStruct.unitR a b).map f = f ⊗ (𝟙_ C : C) := rfl

/-- `unitR` map-functor object projection tensors with the unit (rfl). -/
private theorem unitR_mapFunctor_obj_eq (a b : BraidedDeloop C) {X Z : a ⟶ b} (f : X ⟶ Z) :
    (((TricategoryStruct.unitR a b).toPrelaxFunctor.mapFunctor X Z).obj f) =
      f ⊗ (𝟙_ C : C) := rfl

omit [BraidedCategory C] in
/-- Identity map-functor object projection is the underlying 2-cell (rfl). -/
private theorem id_mapFunctor_obj_eq (a b : BraidedDeloop C) {X Z : a ⟶ b} (f : X ⟶ Z) :
    (((Pseudofunctor.id (a ⟶ b)).toPrelaxFunctor.mapFunctor X Z).obj f) = f := rfl

/-- Right-unitor tensor law for the braided delooping. -/
private theorem rightHTensor (a b : BraidedDeloop C)
    {X Y Z : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (componentIso C (rightAlpha C a b) X Z (f ≫ g)).hom =
      ((TricategoryStruct.unitR a b).mapComp f g).hom ≫
        ((componentIso C (rightAlpha C a b) X Y f).hom ⊗ₘ
          (componentIso C (rightAlpha C a b) Y Z g).hom) ≫
        ((Pseudofunctor.id (a ⟶ b)).mapComp f g).inv := by
  apply (Iso.inv_comp_eq ((TricategoryStruct.unitR a b).mapComp f g)).mp
  set_option backward.isDefEq.respectTransparency false in
    simp only [componentIso, rightAlpha,
      unitR_mapComp_inv_ambient,
      CategoryTheory.NatIso.ofComponents,
      Pseudofunctor.id_mapComp_inv] at ⊢
  have hRight := @MonoidalCategory.rightUnitor_monoidal C _ _
    (CategoryTheory.reverseBraiding C) f g
  simp only [tensorμ_reverseBraiding] at hRight
  set_option backward.isDefEq.respectTransparency false in
    simp only [MonoidalCategory.tensorδ] at hRight ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [hom_comp_eq_tensor, Pseudofunctor.id_map] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [unitR_obj_eq] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [unitR_map_eq] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [unitR_mapFunctor_obj_eq, id_mapFunctor_obj_eq] at ⊢
  rw [CategoryTheory.braiding_inv_tensorUnit_right] at hRight
  set_option backward.isDefEq.respectTransparency false in
    rw [CategoryTheory.braiding_inv_tensorUnit_right (C := C) g] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    rw [MonoidalCategory.unitors_equal] at hRight ⊢
  simp only [MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight] at hRight
  simp only [MonoidalCategory.id_tensorHom,
    MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight] at ⊢
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc, Category.comp_id] at hRight ⊢
  exact hRight.symm

/-- Associator equivalence packaging `assocAlpha` with its unit/tensor laws.

Public `@[no_expose]` field value; body stays hidden to prevent the private
`singleObjEquiv` implementation leaking; use the public projection and `HEq`
bridge lemmas rather than unfolding. -/
@[no_expose]
def assocEquiv {a b c d : BraidedDeloop C} :
    Bicategory.Equivalence
      (TricategoryStruct.compL a b c d)
      (TricategoryStruct.compR a b c d) :=
  letI : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  singleObjEquiv C (assocAlpha C a b c d)
    (assocHUnit C a b c d) (assocHTensor C a b c d)

/-- Left-unitor equivalence packaging `leftAlpha` with its unit/tensor laws.

Public `@[no_expose]` field value; body stays hidden to prevent the private
`singleObjEquiv` implementation leaking; use the public projection and `HEq`
bridge lemmas rather than unfolding. -/
@[no_expose]
def leftEquiv {a b : BraidedDeloop C} :
    Bicategory.Equivalence
      (TricategoryStruct.unitL a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  singleObjEquiv C (leftAlpha C a b)
    (leftHUnit C a b) (leftHTensor C a b)

/-- Right-unitor equivalence packaging `rightAlpha` with its unit/tensor laws.

Public `@[no_expose]` field value; body stays hidden to prevent the private
`singleObjEquiv` implementation leaking; use the public projection and `HEq`
bridge lemmas rather than unfolding. -/
@[no_expose]
def rightEquiv {a b : BraidedDeloop C} :
    Bicategory.Equivalence
      (TricategoryStruct.unitR a b)
      (Pseudofunctor.id (a ⟶ b)) :=
  letI : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  singleObjEquiv C (rightAlpha C a b)
    (rightHUnit C a b) (rightHTensor C a b)

/-- Canonical `TricategoryData` layer for the braided delooping. -/
instance braidedDeloopTricategoryData : TricategoryData (BraidedDeloop C) where
  toTricategoryStruct := CategoryTheory.braidedDeloopTricategoryStruct C
  associator := assocEquiv C
  leftUnitor := leftEquiv C
  rightUnitor := rightEquiv C

/-- Forward associator 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.assoc₂` field (hom component) for the
canonical instance; orientation is left-associated to right-associated. -/
@[simp]
theorem assoc₂_eq (a b c d : BraidedDeloop C) (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    TricategoryData.assoc₂ (B := BraidedDeloop C) f g h = (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : TricategoryData.assoc₂ (B := BraidedDeloop C) f g h =
      (assocEquiv C).hom.app (f, g, h))
    (Eq.trans
      (rfl : (assocEquiv C).hom.app (f, g, h) =
        (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
          (assocHTensor C a b c d)).hom.app (f, g, h))
      (Eq.trans
        (rfl : (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
          (assocHTensor C a b c d)).hom.app (f, g, h) =
          (singleObjLift C (assocAlpha C a b c d) (assocHUnit C a b c d)
            (assocHTensor C a b c d)).app (f, g, h))
        (rfl : (singleObjLift C (assocAlpha C a b c d) (assocHUnit C a b c d)
          (assocHTensor C a b c d)).app (f, g, h) = (𝟙_ C : C))))

/-- Inverse associator 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.associator.inv.app` field (inverse
component) for the canonical instance; orientation is right-associated to
left-associated. -/
@[simp]
theorem assoc₂Inv_eq (a b c d : BraidedDeloop C) (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    (TricategoryData.associator (B := BraidedDeloop C)).inv.app (f, g, h) =
      (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : (TricategoryData.associator (B := BraidedDeloop C)).inv.app (f, g, h) =
      (assocEquiv C).inv.app (f, g, h))
    (Eq.trans
      (rfl : (assocEquiv C).inv.app (f, g, h) =
        (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
          (assocHTensor C a b c d)).inv.app (f, g, h))
      (Eq.trans
        (rfl : (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
          (assocHTensor C a b c d)).inv.app (f, g, h) =
          (singleObjLift C (fun X Y => ((assocAlpha C a b c d) X Y).symm)
            (inv_hunit C (assocAlpha C a b c d) (assocHUnit C a b c d))
            (inv_htensor C (assocAlpha C a b c d)
              (assocHTensor C a b c d))).app (f, g, h))
        (rfl : (singleObjLift C (fun X Y => ((assocAlpha C a b c d) X Y).symm)
          (inv_hunit C (assocAlpha C a b c d) (assocHUnit C a b c d))
          (inv_htensor C (assocAlpha C a b c d)
            (assocHTensor C a b c d))).app (f, g, h) = (𝟙_ C : C))))

/-- Forward left-unitor 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.lUnit₂` field (hom component) for the
canonical instance. -/
@[simp]
theorem lUnit₂_eq (a b : BraidedDeloop C) (f : a ⟶ b) :
    TricategoryData.lUnit₂ (B := BraidedDeloop C) f = (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : TricategoryData.lUnit₂ (B := BraidedDeloop C) f =
      (leftEquiv C).hom.app f)
    (Eq.trans
      (rfl : (leftEquiv C).hom.app f =
        (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
          (leftHTensor C a b)).hom.app f)
      (Eq.trans
        (rfl : (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
          (leftHTensor C a b)).hom.app f =
          (singleObjLift C (leftAlpha C a b) (leftHUnit C a b)
            (leftHTensor C a b)).app f)
        (rfl : (singleObjLift C (leftAlpha C a b) (leftHUnit C a b)
          (leftHTensor C a b)).app f = (𝟙_ C : C))))

/-- Inverse left-unitor 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.lUnit₂Inv` field (inverse component) for
the canonical instance. -/
@[simp]
theorem lUnit₂Inv_eq (a b : BraidedDeloop C) (f : a ⟶ b) :
    TricategoryData.lUnit₂Inv (B := BraidedDeloop C) f = (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : TricategoryData.lUnit₂Inv (B := BraidedDeloop C) f =
      (leftEquiv C).inv.app f)
    (Eq.trans
      (rfl : (leftEquiv C).inv.app f =
        (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
          (leftHTensor C a b)).inv.app f)
      (Eq.trans
        (rfl : (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
          (leftHTensor C a b)).inv.app f =
          (singleObjLift C (fun X Y => ((leftAlpha C a b) X Y).symm)
            (inv_hunit C (leftAlpha C a b) (leftHUnit C a b))
            (inv_htensor C (leftAlpha C a b)
              (leftHTensor C a b))).app f)
        (rfl : (singleObjLift C (fun X Y => ((leftAlpha C a b) X Y).symm)
          (inv_hunit C (leftAlpha C a b) (leftHUnit C a b))
          (inv_htensor C (leftAlpha C a b)
            (leftHTensor C a b))).app f = (𝟙_ C : C))))

/-- Forward right-unitor 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.rUnit₂` field (hom component) for the
canonical instance. -/
@[simp]
theorem rUnit₂_eq (a b : BraidedDeloop C) (f : a ⟶ b) :
    TricategoryData.rUnit₂ (B := BraidedDeloop C) f = (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : TricategoryData.rUnit₂ (B := BraidedDeloop C) f =
      (rightEquiv C).hom.app f)
    (Eq.trans
      (rfl : (rightEquiv C).hom.app f =
        (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
          (rightHTensor C a b)).hom.app f)
      (Eq.trans
        (rfl : (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
          (rightHTensor C a b)).hom.app f =
          (singleObjLift C (rightAlpha C a b) (rightHUnit C a b)
            (rightHTensor C a b)).app f)
        (rfl : (singleObjLift C (rightAlpha C a b) (rightHUnit C a b)
          (rightHTensor C a b)).app f = (𝟙_ C : C))))

/-- Inverse right-unitor 2-cell projects to the canonical unit object.

Exposes the opaque `TricategoryData.rUnit₂Inv` field (inverse component) for
the canonical instance. -/
@[simp]
theorem rUnit₂Inv_eq (a b : BraidedDeloop C) (f : a ⟶ b) :
    TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f = (𝟙_ C : C) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f =
      (rightEquiv C).inv.app f)
    (Eq.trans
      (rfl : (rightEquiv C).inv.app f =
        (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
          (rightHTensor C a b)).inv.app f)
      (Eq.trans
        (rfl : (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
          (rightHTensor C a b)).inv.app f =
          (singleObjLift C (fun X Y => ((rightAlpha C a b) X Y).symm)
            (inv_hunit C (rightAlpha C a b) (rightHUnit C a b))
            (inv_htensor C (rightAlpha C a b)
              (rightHTensor C a b))).app f)
        (rfl : (singleObjLift C (fun X Y => ((rightAlpha C a b) X Y).symm)
          (inv_hunit C (rightAlpha C a b) (rightHUnit C a b))
          (inv_htensor C (rightAlpha C a b)
            (rightHTensor C a b))).app f = (𝟙_ C : C))))

set_option backward.privateInPublic false in
/-- The unit component of the canonical right-unitor equivalence is the
inverse ambient right unitor at the tensor unit. -/
theorem rightEquiv_unit_app_heq (a b : BraidedDeloop C) (f : a ⟶ b) :
    HEq (Pseudofunctor.modIsoApp (rightEquiv C).unit f)
      (MonoidalCategory.rightUnitor (𝟙_ C : C)).symm := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  set_option backward.isDefEq.respectTransparency false in
    exact singleObjEquiv_unit_app_heq C (rightAlpha C a b)
      (rightHUnit C a b) (rightHTensor C a b) f

set_option backward.privateInPublic false in
/-- The counit component of the canonical right-unitor equivalence is the
ambient right unitor at the tensor unit. -/
theorem rightEquiv_counit_app_heq (a b : BraidedDeloop C) (f : a ⟶ b) :
    HEq (Pseudofunctor.modIsoApp (rightEquiv C).counit f)
      (MonoidalCategory.rightUnitor (𝟙_ C : C)) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  set_option backward.isDefEq.respectTransparency false in
    exact singleObjEquiv_counit_app_heq C (rightAlpha C a b)
      (rightHUnit C a b) (rightHTensor C a b) f

set_option backward.privateInPublic false in
/-- The counit component of the canonical left-unitor equivalence is the
ambient right unitor at the tensor unit. -/
theorem leftEquiv_counit_app_heq (a b : BraidedDeloop C) (f : a ⟶ b) :
    HEq (Pseudofunctor.modIsoApp (leftEquiv C).counit f)
      (MonoidalCategory.rightUnitor (𝟙_ C : C)) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  set_option backward.isDefEq.respectTransparency false in
    exact singleObjEquiv_counit_app_heq C (leftAlpha C a b)
      (leftHUnit C a b) (leftHTensor C a b) f

set_option backward.privateInPublic false in
/-- The counit component of the canonical associator equivalence is the
ambient right unitor at the tensor unit. -/
theorem assocEquiv_counit_app_heq (a b c d : BraidedDeloop C)
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (Pseudofunctor.modIsoApp (assocEquiv C).counit (f, g, h))
      (MonoidalCategory.rightUnitor (𝟙_ C : C)) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  set_option backward.isDefEq.respectTransparency false in
    exact singleObjEquiv_counit_app_heq C (assocAlpha C a b c d)
      (assocHUnit C a b c d) (assocHTensor C a b c d) (f, g, h)

/-- Associator naturality source endpoint projects to the ambient-`C` tensor.

Rewriting the generic `((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ≫ assoc₂` endpoint uses only the
public `assoc₂_eq` projection and definitional `braidedComp` unfolding. This
endpoint normalization is later consumed alongside `assocNat_hom_heq` by
downstream transport. -/
@[simp]
theorem assocNat_src_eq (a b c d : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((TricategoryStruct.tensor₂ (TricategoryStruct.tensor₂ u₁ u₂) u₃) ≫
      TricategoryData.assoc₂ (B := BraidedDeloop C) f' g' h')
    = (((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) := by
  rw [assoc₂_eq]
  rfl

/-- Associator naturality target endpoint projects to the ambient-`C` tensor.

Rewriting the generic `assoc₂ ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))` endpoint uses only the
public `assoc₂_eq` projection and definitional `braidedComp` unfolding. This
endpoint normalization is later consumed alongside `assocNat_hom_heq` by
downstream transport. -/
@[simp]
theorem assocNat_tgt_eq (a b c d : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (TricategoryData.assoc₂ (B := BraidedDeloop C) f g h ≫
      TricategoryStruct.tensor₂ u₁ (TricategoryStruct.tensor₂ u₂ u₃))
    = ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃))) := by
  rw [assoc₂_eq]
  rfl

/-- Left-unitor naturality source endpoint projects to the ambient-`C` tensor.

Rewriting uses only the public `lUnit₂_eq` projection, explicit
`whiskerLeft₂` unfolding, and definitional `braidedComp` unfolding. -/
@[simp]
theorem lUnitNat_src_eq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    ((TricategoryStruct.whiskerLeft₂ (𝟙 a) u) ≫
      TricategoryData.lUnit₂ (B := BraidedDeloop C) f')
    = (((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) := by
  rw [lUnit₂_eq]
  rfl

/-- Left-unitor naturality target endpoint projects to the ambient-`C` tensor.

Rewriting uses only the public `lUnit₂_eq` projection and definitional
composition unfolding. -/
@[simp]
theorem lUnitNat_tgt_eq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    (TricategoryData.lUnit₂ (B := BraidedDeloop C) f ≫ u)
    = ((𝟙_ C : C) ⊗ u) := by
  rw [lUnit₂_eq]
  rfl

/-- Inverse right-unitor naturality source endpoint projects to ambient-`C`.

Rewriting uses only the public `rUnit₂Inv_eq` projection and definitional
composition unfolding. -/
@[simp]
theorem rUnitInvNat_src_eq (a b : BraidedDeloop C) (f f' : a ⟶ b)
    (u : f ⟶ f') :
    (u ≫ TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f')
    = (u ⊗ (𝟙_ C : C)) := by
  rw [rUnit₂Inv_eq]
  rfl

/-- Inverse right-unitor naturality target endpoint projects to ambient-`C`.

Rewriting uses only the public `rUnit₂Inv_eq` projection, explicit
`whiskerRight₂` unfolding, and definitional `braidedComp` unfolding. -/
@[simp]
theorem rUnitInvNat_tgt_eq (a b : BraidedDeloop C) (f f' : a ⟶ b)
    (u : f ⟶ f') :
    (TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f ≫
      TricategoryStruct.whiskerRight₂ u (𝟙 b))
    = ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C))) := by
  rw [rUnit₂Inv_eq]
  rfl

/-- `unitSrc` projects to the ambient-`C` normal form.

Right-associated `≫` gives `(𝟙 ⊗ 𝟙) ⊗ (𝟙 ⊗ (𝟙 ⊗ 𝟙))`; proof unfolds only the
public `unitSrc` abbrev and rewrites the three public object projections. -/
@[simp]
theorem unitSrc_eq (a b c : BraidedDeloop C) (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc (B := BraidedDeloop C) f g
    = (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
      ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) := by
  unfold TricategoryData.unitSrc
  rw [rUnit₂Inv_eq, assoc₂_eq, lUnit₂_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Associator naturality projects to the canonical associator composite.

Exposes the opaque `TricategoryData.assocNat` field (hom component) for the
canonical instance with explicit ambient-`C` endpoints. -/
@[simp]
private theorem assocNat_hom_eq (a b c d : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
      ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
      TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom =
    (MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
      (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
      (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  exact Eq.trans
    (rfl : (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
      ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
      TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom =
      (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
        (assocEquiv C).hom.naturality (u₁, u₂, u₃)).hom)
    (Eq.trans
      (rfl : (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
        (assocEquiv C).hom.naturality (u₁, u₂, u₃)).hom =
        (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
          (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
            (assocHTensor C a b c d)).hom.naturality (u₁, u₂, u₃)).hom)
      (Eq.trans
        (rfl : (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
          (singleObjEquiv C (assocAlpha C a b c d) (assocHUnit C a b c d)
            (assocHTensor C a b c d)).hom.naturality (u₁, u₂, u₃)).hom =
          (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
            (singleObjLift C (assocAlpha C a b c d) (assocHUnit C a b c d)
              (assocHTensor C a b c d)).naturality (u₁, u₂, u₃)).hom)
        (rfl : (show ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) from
          (singleObjLift C (assocAlpha C a b c d) (assocHUnit C a b c d)
            (assocHTensor C a b c d)).naturality (u₁, u₂, u₃)).hom =
          (MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
            (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
            (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv)))

set_option backward.isDefEq.respectTransparency false in
/-- Left-unitor naturality projects to the canonical right unitor.

Exposes the opaque `TricategoryData.lUnitNat` field (hom component) for the
canonical instance with explicit ambient-`C` endpoints. -/
@[simp]
private theorem lUnitNat_hom_eq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅ ((𝟙_ C : C) ⊗ u)) from
      TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom =
    (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  have hChain : (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
      ((𝟙_ C : C) ⊗ u)) from
      TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom =
    (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom ≫
      (MonoidalCategory.leftUnitor u).hom ≫
      (MonoidalCategory.leftUnitor u).inv := by
    exact Eq.trans
      (rfl : (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ u)) from
        TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom =
        (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ u)) from
          (leftEquiv C).hom.naturality u).hom)
      (Eq.trans
        (rfl : (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ u)) from
          (leftEquiv C).hom.naturality u).hom =
          (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ u)) from
            (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
              (leftHTensor C a b)).hom.naturality u).hom)
        (Eq.trans
          (rfl : (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ u)) from
            (singleObjEquiv C (leftAlpha C a b) (leftHUnit C a b)
              (leftHTensor C a b)).hom.naturality u).hom =
            (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
              ((𝟙_ C : C) ⊗ u)) from
              (singleObjLift C (leftAlpha C a b) (leftHUnit C a b)
                (leftHTensor C a b)).naturality u).hom)
          (rfl : (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ u)) from
            (singleObjLift C (leftAlpha C a b) (leftHUnit C a b)
              (leftHTensor C a b)).naturality u).hom =
            (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom ≫
              (MonoidalCategory.leftUnitor u).hom ≫
              (MonoidalCategory.leftUnitor u).inv)))
  calc (show ((((𝟙_ C : C) ⊗ u) ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ u)) from
        TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom
      = (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom ≫
          (MonoidalCategory.leftUnitor u).hom ≫
          (MonoidalCategory.leftUnitor u).inv := hChain
    _ = (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom := by
        simp only [Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse right-unitor naturality projects to the canonical inverse left unitor.

Exposes the opaque `TricategoryData.rUnitInvNat` field (hom component) for the
canonical instance with explicit ambient-`C` endpoints. -/
@[simp]
private theorem rUnitInvNat_hom_eq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    (show ((u ⊗ (𝟙_ C : C)) ≅ ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
      TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom =
    (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  have hChain : (show ((u ⊗ (𝟙_ C : C)) ≅
      ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
      TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom =
    (MonoidalCategory.rightUnitor u).hom ≫
      (MonoidalCategory.rightUnitor u).inv ≫
      (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv := by
    exact Eq.trans
      (rfl : (show ((u ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
        TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom =
        (show ((u ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
          (rightEquiv C).inv.naturality u).hom)
      (Eq.trans
        (rfl : (show ((u ⊗ (𝟙_ C : C)) ≅
          ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
          (rightEquiv C).inv.naturality u).hom =
          (show ((u ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
            (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
              (rightHTensor C a b)).inv.naturality u).hom)
        (Eq.trans
          (rfl : (show ((u ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
            (singleObjEquiv C (rightAlpha C a b) (rightHUnit C a b)
              (rightHTensor C a b)).inv.naturality u).hom =
            (show ((u ⊗ (𝟙_ C : C)) ≅
              ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
              (singleObjLift C (fun X Y => ((rightAlpha C a b) X Y).symm)
                (inv_hunit C (rightAlpha C a b) (rightHUnit C a b))
                (inv_htensor C (rightAlpha C a b)
                  (rightHTensor C a b))).naturality u).hom)
          (rfl : (show ((u ⊗ (𝟙_ C : C)) ≅
            ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
            (singleObjLift C (fun X Y => ((rightAlpha C a b) X Y).symm)
              (inv_hunit C (rightAlpha C a b) (rightHUnit C a b))
              (inv_htensor C (rightAlpha C a b)
                (rightHTensor C a b))).naturality u).hom =
            (MonoidalCategory.rightUnitor u).hom ≫
              (MonoidalCategory.rightUnitor u).inv ≫
              (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv)))
  calc (show ((u ⊗ (𝟙_ C : C)) ≅
        ((𝟙_ C : C) ⊗ (u ⊗ (𝟙_ C : C)))) from
        TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom
      = (MonoidalCategory.rightUnitor u).hom ≫
          (MonoidalCategory.rightUnitor u).inv ≫
          (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv := hChain
    _ = (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv := by
        simp only [Iso.hom_inv_id_assoc]

set_option backward.privateInPublic false in
/-- Public heterogeneous bridge for associator naturality.

Compares the raw `TricategoryData.assocNat ... .hom` with the explicit ambient-`C`
normal form proved by private `assocNat_hom_eq`. The `HEq` header does not force the
source/target object types to be definitionally unified, so it elaborates without
unfolding private `singleObjEquiv` internals. Downstream users should specialize this
bridge and use `cases`/`eq_of_heq` only after their endpoint types have been normalized
by the six object projection lemmas (`assoc₂_eq`, `assoc₂Inv_eq`, `lUnit₂_eq`,
`lUnit₂Inv_eq`, `rUnit₂_eq`, `rUnit₂Inv_eq`). -/
theorem assocNat_hom_heq (a b c d : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom
      ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
        (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
        (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv) := by
  set_option backward.isDefEq.respectTransparency false in
    rfl

set_option backward.privateInPublic false in
/-- Public heterogeneous bridge for left-unitor naturality.

Compares the raw `TricategoryData.lUnitNat ... .hom` with the explicit ambient-`C`
normal form proved by private `lUnitNat_hom_eq`. The `HEq` header does not force the
source/target object types to be definitionally unified, so it elaborates without
unfolding private `singleObjEquiv` internals. Downstream users should specialize this
bridge and use `cases`/`eq_of_heq` only after their endpoint types have been normalized
by the six object projection lemmas (`assoc₂_eq`, `assoc₂Inv_eq`, `lUnit₂_eq`,
`lUnit₂Inv_eq`, `rUnit₂_eq`, `rUnit₂Inv_eq`). -/
theorem lUnitNat_hom_heq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    HEq (TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom
      ((MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom) := by
  apply heq_of_eq
  set_option backward.isDefEq.respectTransparency false in
    change (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom ≫
        (MonoidalCategory.leftUnitor u).hom ≫
        (MonoidalCategory.leftUnitor u).inv =
      (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom
  simp only [Iso.hom_inv_id, Category.comp_id]

set_option backward.privateInPublic false in
/-- Public heterogeneous bridge for inverse right-unitor naturality.

Compares the raw `TricategoryData.rUnitInvNat ... .hom` with the explicit ambient-`C`
normal form proved by private `rUnitInvNat_hom_eq`. The `HEq` header does not force the
source/target object types to be definitionally unified, so it elaborates without
unfolding private `singleObjEquiv` internals. Downstream users should specialize this
bridge and use `cases`/`eq_of_heq` only after their endpoint types have been normalized
by the six object projection lemmas (`assoc₂_eq`, `assoc₂Inv_eq`, `lUnit₂_eq`,
`lUnit₂Inv_eq`, `rUnit₂_eq`, `rUnit₂Inv_eq`). -/
theorem rUnitInvNat_hom_heq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    HEq (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom
      ((MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv) := by
  apply heq_of_eq
  set_option backward.isDefEq.respectTransparency false in
    change (MonoidalCategory.rightUnitor u).hom ≫
        (MonoidalCategory.rightUnitor u).inv ≫
        (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv =
      (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv
  simp only [Iso.hom_inv_id_assoc]

set_option backward.privateInPublic false in
/-- Public whole-Iso heterogeneous bridge for associator naturality.

Transports the entire `TricategoryData.assocNat` isomorphism for
`squareTensorRight_heq'`/`squareTensorLeft_heq'` consumers, following the
`TriDual.Op.assocNat_op` precedent. Derived from the hom-level bridge
`assocNat_hom_heq` plus the public source/target equalities `assocNat_src_eq`
and `assocNat_tgt_eq` via `heq_iso_of_hom`, without unfolding private `Data`
implementation. -/
theorem assocNat_heq (a b c d : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃)
      (MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
        MonoidalCategory.associator u₁ u₂ u₃ ≪≫
        (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm) := by
  have hhom := assocNat_hom_heq C a b c d f f' g g' h h' u₁ u₂ u₃
  have hsrc := assocNat_src_eq C a b c d f f' g g' h h' u₁ u₂ u₃
  have htgt := assocNat_tgt_eq C a b c d f f' g g' h h' u₁ u₂ u₃
  have hJ : ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
      MonoidalCategory.associator u₁ u₂ u₃ ≪≫
      (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm).hom) =
    ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
      (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
      (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv) := by
    simp [Iso.trans_hom, Iso.symm_hom]
  have hhom' : HEq (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom
      ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
        MonoidalCategory.associator u₁ u₂ u₃ ≪≫
        (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm).hom) := by
    rw [hJ]
    exact hhom
  exact heq_iso_of_hom hsrc htgt hhom'

set_option backward.privateInPublic false in
/-- Public whole-Iso heterogeneous bridge for left-unitor naturality.

Transports the entire `TricategoryData.lUnitNat` isomorphism for
`squareTensorRight_heq'`/`squareTensorLeft_heq'` consumers, following the
`TriDual.Op.lUnitNat_op` precedent. Derived from `lUnitNat_hom_heq` plus
`lUnitNat_src_eq`/`lUnitNat_tgt_eq` via `heq_iso_of_hom`. -/
theorem lUnitNat_heq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    HEq (TricategoryData.lUnitNat (B := BraidedDeloop C) u)
      (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)) := by
  have hhom := lUnitNat_hom_heq C a b f f' u
  have hsrc := lUnitNat_src_eq C a b f f' u
  have htgt := lUnitNat_tgt_eq C a b f f' u
  exact heq_iso_of_hom hsrc htgt hhom

set_option backward.privateInPublic false in
/-- Public whole-Iso heterogeneous bridge for forward right-unitor
naturality. -/
theorem rUnitNat_heq (a b : BraidedDeloop C) (f f' : a ⟶ b)
    (u : f ⟶ f') :
    HEq ((TricategoryData.rightUnitor (B := BraidedDeloop C)
      (a := a) (b := b)).hom.naturality u)
      (MonoidalCategory.rightUnitor (u ⊗ (𝟙_ C : C)) ≪≫
        MonoidalCategory.rightUnitor u ≪≫
          (MonoidalCategory.leftUnitor u).symm) := by
  let : Subsingleton (MonoidalSingleObj C) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  set_option backward.isDefEq.respectTransparency false in
    rfl

set_option backward.privateInPublic false in
/-- Public whole-Iso heterogeneous bridge for inverse right-unitor naturality.

Transports the entire `TricategoryData.rUnitInvNat` isomorphism for
`squareTensorRight_heq'`/`squareTensorLeft_heq'` consumers, following the
`TriDual.Op.rUnitInvNat_op` precedent. Derived from `rUnitInvNat_hom_heq` plus
`rUnitInvNat_src_eq`/`rUnitInvNat_tgt_eq` via `heq_iso_of_hom`. -/
theorem rUnitInvNat_heq (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    HEq (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u)
      (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).symm := by
  have hhom := rUnitInvNat_hom_heq C a b f f' u
  have hsrc := rUnitInvNat_src_eq C a b f f' u
  have htgt := rUnitInvNat_tgt_eq C a b f f' u
  have hhom' : HEq (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom
      (((MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).symm).hom) := by
    rw [Iso.symm_hom]
    exact hhom
  exact heq_iso_of_hom hsrc htgt hhom'

set_option backward.privateInPublic false in
/-- Public heterogeneous bridge for pentagonator target pasting.

Preserves the generic `pentTgtNat` spine and replaces only the two private
`assocNat` leaves by same-typed `eqToHom`-sandwiched public normal forms. -/
theorem pentTgtNat_heq (a b c d e : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d) (i i' : d ⟶ e)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    HEq (TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄)
      (𝟙
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂
              (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
            TricategoryData.pentTgt f' g' h' i') ⊗≫
        Bicategory.whiskerRight
          (eqToHom (assocNat_src_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
            (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄) ≫
            ((MonoidalCategory.rightUnitor (((TricategoryStruct.tensor₂ u₁ u₂) ⊗ u₃) ⊗ u₄)).hom ≫
              (MonoidalCategory.associator (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom ≫
              (MonoidalCategory.leftUnitor ((TricategoryStruct.tensor₂ u₁ u₂) ⊗ (u₃ ⊗ u₄))).inv) ≫
            eqToHom (assocNat_tgt_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
              (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).symm)
          (TricategoryData.assoc₂ (B := BraidedDeloop C) f' g' (h' ≫ i')) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryData.assoc₂ (B := BraidedDeloop C) (f ≫ g) h i)
          (eqToHom (assocNat_src_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
            u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)) ≫
            ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ (TricategoryStruct.tensor₂ u₃ u₄))).hom ≫
              (MonoidalCategory.associator u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom ≫
              (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ (TricategoryStruct.tensor₂ u₃ u₄)))).inv) ≫
            eqToHom (assocNat_tgt_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
              u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).symm) ⊗≫
        𝟙
          (TricategoryData.pentTgt f g h i ≫
            TricategoryStruct.tensor₂ u₁
              (TricategoryStruct.tensor₂ u₂
                (TricategoryStruct.tensor₂ u₃ u₄)))) := by
  have s₁ := assocNat_src_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
    (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄
  have r₁ := assocNat_tgt_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
    (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄
  have s₂ := assocNat_src_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
    u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)
  have r₂ := assocNat_tgt_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
    u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)
  have h₁ := assocNat_hom_heq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
    (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄
  have h₂ := assocNat_hom_heq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
    u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)
  have hv₁ :
      (TricategoryData.assocNat (B := BraidedDeloop C)
        (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom =
      (eqToHom s₁ ≫
        ((MonoidalCategory.rightUnitor (((TricategoryStruct.tensor₂ u₁ u₂) ⊗ u₃) ⊗ u₄)).hom ≫
          (MonoidalCategory.associator (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom ≫
          (MonoidalCategory.leftUnitor ((TricategoryStruct.tensor₂ u₁ u₂) ⊗ (u₃ ⊗ u₄))).inv) ≫
        eqToHom r₁.symm) := (conj_eqToHom_iff_heq _ _ s₁ r₁).mpr h₁
  have hv₂ :
      (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂
        (TricategoryStruct.tensor₂ u₃ u₄)).hom =
      (eqToHom s₂ ≫
        ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ (TricategoryStruct.tensor₂ u₃ u₄))).hom ≫
          (MonoidalCategory.associator u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom ≫
          (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ (TricategoryStruct.tensor₂ u₃ u₄)))).inv) ≫
        eqToHom r₂.symm) := (conj_eqToHom_iff_heq _ _ s₂ r₂).mpr h₂
  apply heq_of_eq
  unfold TricategoryData.pentTgtNat
  rw [hv₁, hv₂]

set_option backward.privateInPublic false in
/-- Public heterogeneous bridge for pentagonator source pasting.

Preserves the generic `pentSrcNat` spine literally and replaces only the three
private leaves (`squareTensorRight`, middle `assocNat`, `squareTensorLeft`) by
same-typed `eqToHom`-sandwiched public normal forms. -/
theorem pentSrcNat_heq (a b c d e : BraidedDeloop C)
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d) (i i' : d ⟶ e)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    HEq (TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄)
      (𝟙
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂
              (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
            TricategoryData.pentSrc f' g' h' i') ⊗≫
        Bicategory.whiskerRight
          ((eqToHom (by rw [assoc₂_eq C a b c d f' g' h']; rfl) ≫
            (TricategoryStruct.squareTensorRight
              (MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
                MonoidalCategory.associator u₁ u₂ u₃ ≪≫
                (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm) u₄).hom ≫
            eqToHom (by rw [assoc₂_eq C a b c d f g h]; rfl)) :
            TricategoryStruct.tensor₂
                (TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
              TricategoryStruct.whiskerRight₂
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    f' g' h') i' ⟶
              TricategoryStruct.whiskerRight₂
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    f g h) i ≫
                TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁
                    (TricategoryStruct.tensor₂ u₂ u₃)) u₄)
          (TricategoryData.assoc₂ (B := BraidedDeloop C) f' (g' ≫ h') i' ≫
            TricategoryStruct.whiskerLeft₂ f'
              (TricategoryData.assoc₂ (B := BraidedDeloop C)
                g' h' i')) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryStruct.whiskerRight₂
            (TricategoryData.assoc₂ (B := BraidedDeloop C) f g h) i)
          (Bicategory.whiskerRight
            ((eqToHom (assocNat_src_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
              u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄) ≫
              ((MonoidalCategory.rightUnitor ((u₁ ⊗ (TricategoryStruct.tensor₂ u₂ u₃)) ⊗ u₄)).hom ≫
                (MonoidalCategory.associator u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom ≫
                (MonoidalCategory.leftUnitor (u₁ ⊗ ((TricategoryStruct.tensor₂ u₂ u₃) ⊗ u₄))).inv) ≫
              eqToHom (assocNat_tgt_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
                u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).symm) :
              TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁
                    (TricategoryStruct.tensor₂ u₂ u₃)) u₄ ≫
                TricategoryData.assoc₂ (B := BraidedDeloop C)
                  f' (g' ≫ h') i' ⟶
                TricategoryData.assoc₂ (B := BraidedDeloop C)
                  f (g ≫ h) i ≫
                TricategoryStruct.tensor₂ u₁
                  (TricategoryStruct.tensor₂
                    (TricategoryStruct.tensor₂ u₂ u₃) u₄))
            (TricategoryStruct.whiskerLeft₂ f'
              (TricategoryData.assoc₂ (B := BraidedDeloop C)
                g' h' i'))) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryStruct.whiskerRight₂
            (TricategoryData.assoc₂ (B := BraidedDeloop C) f g h) i ≫
            TricategoryData.assoc₂ (B := BraidedDeloop C)
              f (g ≫ h) i)
          ((eqToHom (by rw [assoc₂_eq C b c d e g' h' i']; rfl) ≫
              (TricategoryStruct.squareTensorLeft u₁
                (MonoidalCategory.rightUnitor ((u₂ ⊗ u₃) ⊗ u₄) ≪≫
                  MonoidalCategory.associator u₂ u₃ u₄ ≪≫
                  (MonoidalCategory.leftUnitor
                    (u₂ ⊗ (u₃ ⊗ u₄))).symm)).hom ≫
              eqToHom (by rw [assoc₂_eq C b c d e g h i]; rfl)) :
            TricategoryStruct.tensor₂ u₁
                (TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₂ u₃) u₄) ≫
                TricategoryStruct.whiskerLeft₂ f'
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    g' h' i') ⟶
              TricategoryStruct.whiskerLeft₂ f
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    g h i) ≫
                TricategoryStruct.tensor₂ u₁
                  (TricategoryStruct.tensor₂ u₂
                    (TricategoryStruct.tensor₂ u₃ u₄))) ⊗≫
        𝟙
          (TricategoryData.pentSrc f g h i ≫
            TricategoryStruct.tensor₂ u₁
              (TricategoryStruct.tensor₂ u₂
                (TricategoryStruct.tensor₂ u₃ u₄)))) := by
  have sM := assocNat_src_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
    u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄
  have rM := assocNat_tgt_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
    u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄
  have hM := assocNat_hom_heq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
    u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄
  have hvM :
      (TricategoryData.assocNat (B := BraidedDeloop C) u₁
        (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom =
      (eqToHom sM ≫
        ((MonoidalCategory.rightUnitor ((u₁ ⊗ (TricategoryStruct.tensor₂ u₂ u₃)) ⊗ u₄)).hom ≫
          (MonoidalCategory.associator u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom ≫
          (MonoidalCategory.leftUnitor (u₁ ⊗ ((TricategoryStruct.tensor₂ u₂ u₃) ⊗ u₄))).inv) ≫
        eqToHom rM.symm) := (conj_eqToHom_iff_heq _ _ sM rM).mpr hM
  have hAssocR := assocNat_heq C a b c d f f' g g' h h' u₁ u₂ u₃
  have hqR := assoc₂_eq C a b c d f' g' h'
  have hpR := assoc₂_eq C a b c d f g h
  have hvR := TricategoryStruct.squareTensorRight_heq hqR hpR _ _ hAssocR u₄
  have hAssocL := assocNat_heq C b c d e g g' h h' i i' u₂ u₃ u₄
  have hqL := assoc₂_eq C b c d e g' h' i'
  have hpL := assoc₂_eq C b c d e g h i
  have hvL := TricategoryStruct.squareTensorLeft_heq u₁ hqL hpL _ _ hAssocL
  apply heq_of_eq
  unfold TricategoryData.pentSrcNat
  rw [hvR, hvM, hvL]; rfl

end BraidedDeloop
end CategoryTheory
