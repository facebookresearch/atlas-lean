/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Natural endomorphisms and ordinary right derivation

A natural endomorphism of the identity acts on cycles and homology through
its actual components. Kernel/cokernel map data prove the homology equation.
Whiskering on the source or target of an additive functor then agrees with
its actual coefficient action or its homology component after right derivation.
-/

@[expose] public noncomputable section

universe uC vC uD vD uι

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Native homology maps respect a natural endomorphism of the identity through the
actual cycle inclusion and homology projection. -/
lemma ShortComplex.homologyMap_mapNatTrans_id (ζ : 𝟭 C ⟶ 𝟭 C) (S : ShortComplex C) :
    ShortComplex.homologyMap (S.mapNatTrans ζ) = ζ.app S.homology := by
  let h := S.leftHomologyData
  let γ : ShortComplex.LeftHomologyMapData (S.mapNatTrans ζ) h h := {
    φK := ζ.app h.K
    φH := ζ.app h.H
    commi := by
      change ζ.app h.K ≫ h.i = h.i ≫ ζ.app S.X₂
      simpa only [Functor.id_map] using (ζ.naturality h.i).symm
    commf' := by
      change h.f' ≫ ζ.app h.K = ζ.app S.X₁ ≫ h.f'
      simpa only [Functor.id_map] using ζ.naturality h.f'
    commπ := by
      simpa only [Functor.id_map] using ζ.naturality h.π }
  apply (cancel_mono h.homologyIso.hom).1
  have hζ : h.homologyIso.hom ≫ ζ.app h.H =
      ζ.app S.homology ≫ h.homologyIso.hom := by
    simpa only [Functor.id_map] using ζ.naturality h.homologyIso.hom
  exact γ.homologyMap_comm.trans hζ

/-- The complex map with the actual degree components ζ(Kⁱ) induces ζ(HⁱK). -/
lemma _root_.HomologicalComplex.homologyMap_mapNatTrans_id
    (ζ : 𝟭 C ⟶ 𝟭 C) {ι : Type uι} (c : ComplexShape ι)
    (K : HomologicalComplex C c) (i : ι) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex ζ c).app K) i =
      ζ.app (K.homology i) := by
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans ζ) = _
  exact ShortComplex.homologyMap_mapNatTrans_id ζ (K.sc i)

namespace Functor

variable [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]

/-- Source identity-endomorphisms are the actual coefficient maps on right-derived terms. -/
lemma rightDerived_whiskerRight_id_app (γ : 𝟭 C ⟶ 𝟭 C) (X : C)
    (I : InjectiveResolution X) (n : ℕ) :
    (NatTrans.rightDerived (whiskerRight γ F) n).app X =
      (F.rightDerived n).map (γ.app X) := by
  let ψ : I.cocomplex ⟶ I.cocomplex :=
    (NatTrans.mapHomologicalComplex γ (.up ℕ)).app I.cocomplex
  let ι₀ : X ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hι : I.ι.f 0 ≫ ψ.f 0 = γ.app X ≫ I.ι.f 0 := by
    change ι₀ ≫ γ.app (I.cocomplex.X 0) = γ.app X ≫ ι₀
    simpa only [Functor.id_map] using γ.naturality ι₀
  have hmap := I.isoRightDerivedObj_hom_naturality
    (γ.app X) I ψ hι F n
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hmap
  have hψ : (NatTrans.mapHomologicalComplex (whiskerRight γ F) (.up ℕ)).app I.cocomplex =
      (F.mapHomologicalComplex (.up ℕ)).map ψ := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  rw [I.rightDerived_app_eq (whiskerRight γ F) n, hψ]
  change (I.isoRightDerivedObj F n).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map ψ) n ≫
        (I.isoRightDerivedObj F n).inv = (F.rightDerived n).map (γ.app X)
  apply (cancel_mono (I.isoRightDerivedObj F n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hmap.symm

/-- Target identity-endomorphisms act through the actual homology component. -/
lemma rightDerived_whiskerLeft_id_app (ζ : 𝟭 D ⟶ 𝟭 D) (X : C)
    (I : InjectiveResolution X) (n : ℕ) :
    (NatTrans.rightDerived (whiskerLeft F ζ) n).app X = ζ.app ((F.rightDerived n).obj X) := by
  have hψ : (NatTrans.mapHomologicalComplex (whiskerLeft F ζ) (.up ℕ)).app I.cocomplex =
      (NatTrans.mapHomologicalComplex ζ (.up ℕ)).app
        ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  rw [I.rightDerived_app_eq (whiskerLeft F ζ) n, hψ]
  simp only [HomologicalComplex.homologyFunctor_map]
  rw [HomologicalComplex.homologyMap_mapNatTrans_id]
  change (I.isoRightDerivedObj F n).hom ≫
      ζ.app (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology n) ≫
        (I.isoRightDerivedObj F n).inv = ζ.app ((F.rightDerived n).obj X)
  have h : (I.isoRightDerivedObj F n).hom ≫
      ζ.app (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology n) =
        ζ.app ((F.rightDerived n).obj X) ≫ (I.isoRightDerivedObj F n).hom := by
    simpa only [Functor.id_obj, Functor.id_map, HomologicalComplex.homologyFunctor_obj] using
      ζ.naturality (I.isoRightDerivedObj F n).hom
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f : (F.rightDerived n).obj X ⟶
      (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology n) =>
        f ≫ (I.isoRightDerivedObj F n).inv) h

end Functor

end CategoryTheory
