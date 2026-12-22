/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexNatTrans
public import MathlibExt.Algebra.Homology.HomotopyIsoTransport

/-!
# Natural isomorphisms and native Hom-complex transport

A natural isomorphism between additive functors transports the native
linear Hom complex by its actual inverse source and forward target maps.
The native differential commutes with this transport. Its comparison
with the original functor maps follows from the mixed cochain square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.NatIso

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ} {F G : V ⥤ W} [F.Additive] [G.Additive]

/-- The actual inverse-source and forward-target maps transport the native Hom complex. -/
def linearHomComplexIso (γ : F ≅ G) :
    linearHomComplex R
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≅
    linearHomComplex R
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) := by
  let eC := (γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C
  let eA := (γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A
  refine
    { hom :=
        { f := fun n => ModuleCat.ofHom
            { toFun := fun h => ((Cochain.ofHom eC.inv).comp h (zero_add n)).comp
                (Cochain.ofHom eA.hom) (add_zero n)
              map_add' := fun h k => by
                simp only [Cochain.comp_add, Cochain.add_comp]
              map_smul' := fun r h => by
                rw [Cochain.comp_smul, Cochain.smul_comp] }
          comm' := fun n m _ => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro h
            change HomComplex.δ n m
              (((Cochain.ofHom eC.inv).comp h (zero_add n)).comp
                (Cochain.ofHom eA.hom) (add_zero n)) =
              ((Cochain.ofHom eC.inv).comp (HomComplex.δ n m h) (zero_add m)).comp
                (Cochain.ofHom eA.hom) (add_zero m)
            rw [HomComplex.δ_comp_ofHom, HomComplex.δ_ofHom_comp] }
      inv :=
        { f := fun n => ModuleCat.ofHom
            { toFun := fun h => ((Cochain.ofHom eC.hom).comp h (zero_add n)).comp
                (Cochain.ofHom eA.inv) (add_zero n)
              map_add' := fun h k => by
                simp only [Cochain.comp_add, Cochain.add_comp]
              map_smul' := fun r h => by
                rw [Cochain.comp_smul, Cochain.smul_comp] }
          comm' := fun n m _ => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro h
            change HomComplex.δ n m
              (((Cochain.ofHom eC.hom).comp h (zero_add n)).comp
                (Cochain.ofHom eA.inv) (add_zero n)) =
              ((Cochain.ofHom eC.hom).comp (HomComplex.δ n m h) (zero_add m)).comp
                (Cochain.ofHom eA.inv) (add_zero m)
            rw [HomComplex.δ_comp_ofHom, HomComplex.δ_ofHom_comp] }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply HomologicalComplex.hom_f_injective
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply Cochain.ext
    intro p q hpq
    change ((((Cochain.ofHom eC.hom).comp
      (((Cochain.ofHom eC.inv).comp h (zero_add n)).comp
        (Cochain.ofHom eA.hom) (add_zero n)) (zero_add n)).comp
      (Cochain.ofHom eA.inv) (add_zero n)).v p q hpq) = h.v p q hpq
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v]
    have hC : eC.hom.f p ≫ eC.inv.f p = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k => k.f p) eC.hom_inv_id
    have hA : eA.hom.f q ≫ eA.inv.f q = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k => k.f q) eA.hom_inv_id
    calc
      _ = (eC.hom.f p ≫ eC.inv.f p) ≫ h.v p q hpq ≫ (eA.hom.f q ≫ eA.inv.f q) := by
        simp only [Category.assoc]
      _ = h.v p q hpq := by rw [hC, hA, Category.id_comp, Category.comp_id]
  · apply HomologicalComplex.hom_f_injective
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply Cochain.ext
    intro p q hpq
    change ((((Cochain.ofHom eC.inv).comp
      (((Cochain.ofHom eC.hom).comp h (zero_add n)).comp
        (Cochain.ofHom eA.inv) (add_zero n)) (zero_add n)).comp
      (Cochain.ofHom eA.hom) (add_zero n)).v p q hpq) = h.v p q hpq
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v]
    have hC : eC.inv.f p ≫ eC.hom.f p = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k => k.f p) eC.inv_hom_id
    have hA : eA.inv.f q ≫ eA.hom.f q = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k => k.f q) eA.inv_hom_id
    calc
      _ = (eC.inv.f p ≫ eC.hom.f p) ≫ h.v p q hpq ≫ (eA.inv.f q ≫ eA.hom.f q) := by
        simp only [Category.assoc]
      _ = h.v p q hpq := by rw [hC, hA, Category.id_comp, Category.comp_id]

/-- Each forward component is the original cochain composed with the actual endpoint maps. -/
@[simp]
theorem linearHomComplexIso_hom_f_apply (γ : F ≅ G) (n : ℤ)
    (h : Cochain ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n) :
    (γ.linearHomComplexIso R (C := C) (A := A)).hom.f n h =
      ((Cochain.ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C).inv)).comp
        h (zero_add n)).comp
          (Cochain.ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A).hom))
          (add_zero n) := rfl

/-- Each inverse component uses the actual forward source and inverse target maps. -/
@[simp]
theorem linearHomComplexIso_inv_f_apply (γ : F ≅ G) (n : ℤ)
    (h : Cochain ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n) :
    (γ.linearHomComplexIso R (C := C) (A := A)).inv.f n h =
      ((Cochain.ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C).hom)).comp
        h (zero_add n)).comp
          (Cochain.ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A).inv))
          (add_zero n) := rfl

/-- The actual Hom-complex transport reads the existing native homotopy Iso transport. -/
theorem linearHomComplexIso_ofHomotopy (γ : F ≅ G) {f g : C ⟶ A}
    (h : Homotopy ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    (γ.linearHomComplexIso R (C := C) (A := A)).hom.f (-1) (Cochain.ofHomotopy h) =
      Cochain.ofHomotopy
        (Homotopy.equivOfIso ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C).symm
          ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) h) := by
  rw [linearHomComplexIso_hom_f_apply, Cochain.ofHomotopy_equivOfIso]
  rfl

/-- The original native mapped homotopy cochain is carried to the other mapped cochain. -/
theorem linearHomComplexIso_mapHomotopy (γ : F ≅ G) {f g : C ⟶ A} (h : Homotopy f g) :
    (γ.linearHomComplexIso R (C := C) (A := A)).hom.f (-1)
        (Cochain.ofHomotopy (F.mapHomotopy h)) =
      Cochain.ofHomotopy (G.mapHomotopy h) := by
  rw [linearHomComplexIso_hom_f_apply, Cochain.ofHomotopy_mapHomotopy,
    Cochain.ofHomotopy_mapHomotopy]
  exact Cochain.map_natIso γ (Cochain.ofHomotopy h)

/-- The transported homotopy cochain has the actual mapped endpoint difference. -/
theorem linearHomComplexIso_mapHomotopy_δ (γ : F ≅ G) {f g : C ⟶ A}
    (h : Homotopy f g) :
    HomComplex.δ (-1) 0
      ((γ.linearHomComplexIso R (C := C) (A := A)).hom.f (-1)
        (Cochain.ofHomotopy (F.mapHomotopy h))) =
      Cochain.ofHom ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) -
        Cochain.ofHom ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  rw [linearHomComplexIso_mapHomotopy, HomComplex.δ_ofHomotopy]

/-- The identity natural isomorphism has identity native Hom-complex transport. -/
@[simp]
theorem linearHomComplexIso_refl :
    (Iso.refl F).linearHomComplexIso R (C := C) (A := A) =
      Iso.refl (linearHomComplex R
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)) := by
  apply Iso.ext
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  apply Cochain.ext
  intro p q hpq
  change ((((Cochain.ofHom (𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C))).comp
    h (zero_add n)).comp
      (Cochain.ofHom (𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)))
      (add_zero n)).v p q hpq) = h.v p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

/-- Composition of natural isomorphisms composes the actual native Hom-complex transports. -/
theorem linearHomComplexIso_trans {H : V ⥤ W} [H.Additive] (γ : F ≅ G) (η : G ≅ H) :
    (γ ≪≫ η).linearHomComplexIso R (C := C) (A := A) =
      γ.linearHomComplexIso R ≪≫ η.linearHomComplexIso R := by
  apply Iso.ext
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    linearHomComplexIso_hom_f_apply]
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  change (((η.inv.app (C.X p) ≫ γ.inv.app (C.X p)) ≫ h.v p q hpq) ≫
    (γ.hom.app (A.X q) ≫ η.hom.app (A.X q))) =
      (η.inv.app (C.X p) ≫ ((γ.inv.app (C.X p) ≫ h.v p q hpq) ≫ γ.hom.app (A.X q))) ≫
        η.hom.app (A.X q)
  simp only [Category.assoc]

end CategoryTheory.NatIso

namespace CochainComplex

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]
  {W : Type u'} [Category.{v} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ} {F G : V ⥤ W}
  [F.Additive] [G.Additive] [F.Linear R] [G.Linear R]

/-- The canonical endpoint transport compares the two original native functor maps. -/
theorem linearHomComplexMapFunctor_natIso (γ : F ≅ G) :
    linearHomComplexMapFunctor R F (C := C) (A := A) ≫
      (γ.linearHomComplexIso R (C := C) (A := A)).hom =
        linearHomComplexMapFunctor R G := by
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change (γ.linearHomComplexIso R).hom.f n (h.map F) = h.map G
  rw [NatIso.linearHomComplexIso_hom_f_apply]
  exact Cochain.map_natIso γ h

end CochainComplex
