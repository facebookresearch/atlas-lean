/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.PreservedFamilyQuotient
public import MathlibExt.CategoryTheory.Subobject.PreservedImageFactors
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Forgetting scalars preserves actual family and quotient maps

Native limits and colimits of the forgetful functor supply all specific
preservation hypotheses. The integer cokernel of multiplication by2 carries a
nonzero class, read independently by reduction mod2. The maps multiplying by3
retain that class, while multiplication by2 kills it. The intersection of the
2Z/3Z ranges and the sum of 24Z/36Z ranges retain their actual ambient arrows.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ForgetfulFamilyTransport

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := AddCommGrpCat.{0}
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ D := forget₂ C D
private def mult (n : ℤ) : Z ⟶ Z := ModuleCat.ofHom (n • LinearMap.id)
private def mod2 : Z ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod 2), map_add' := Int.cast_add
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Int.coe_castAddHom] using (Int.castAddHom (ZMod 2)).map_zsmul a x }

private instance mult2_mono : Mono (mult 2) := by
  constructor
  intro A f g h
  apply ModuleCat.hom_ext
  ext x
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, mult, ModuleCat.hom_ofHom,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using
    congrArg (fun k => k.hom x) h
private instance mod2_epi : Epi mod2 := by
  constructor
  intro A f g h
  apply ModuleCat.hom_ext
  ext z
  simp only [ModuleCat.coe_of] at z
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective z
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, mod2, ModuleCat.hom_ofHom, hx] using
    congrArg (fun k => k.hom x) h

example : Mono (F.map (mult 2)) ∧ Epi (F.map mod2) :=
  ⟨Functor.mapped_mono_of_preserved_kernel F (mult 2),
    Functor.mapped_epi_of_preserved_cokernel F mod2⟩

private def reader : cokernel (F.map (mult 2)) ⟶ F.obj (ModuleCat.of ℤ (ZMod 2)) :=
  cokernel.desc (F.map (mult 2)) (F.map mod2) (by
    rw [← F.map_comp]
    have h : mult 2 ≫ mod2 = 0 := by ext x; change ((2*x : ℤ) : ZMod 2) = 0; simp
    rw [h, F.map_zero])

private def comparison := PreservesCokernel.iso F (mult 2)
private def rawUnit : Z ⟶ cokernel (mult 2) := cokernel.π (mult 2)

example : reader.hom (comparison.hom.hom ((F.map rawUnit).hom 1)) = (1 : ZMod 2) := by
  have h := PreservesCokernel.π_iso_hom F (mult 2)
  have hv := congrArg (fun f => f.hom 1) (congrArg (fun f => f ≫ reader) h)
  simpa only [reader, Category.assoc, cokernel.π_desc, rawUnit] using hv

private def scalarMap (k : ℤ) : cokernel (mult 2) ⟶ cokernel (mult 2) :=
  cokernel.map (mult 2) (mult 2) (mult k) (mult k) (by ext x; ring)
private def forgottenScalarMap (k : ℤ) : cokernel (F.map (mult 2)) ⟶ cokernel (F.map (mult 2)) :=
  cokernel.map (F.map (mult 2)) (F.map (mult 2)) (F.map (mult k)) (F.map (mult k))
    (by rw [← F.map_comp, ← F.map_comp]; congr 1; ext x; ring)

example : comparison.hom ≫ forgottenScalarMap 3 = F.map (scalarMap 3) ≫ comparison.hom :=
  Functor.preservedCokernel_square F (mult 2) (mult 2) (mult 3) (mult 3) (by ext x; ring)

example : reader.hom ((forgottenScalarMap 3).hom ((cokernel.π (F.map (mult 2))).hom 1)) =
    (1 : ZMod 2) := by
  have h := cokernel.π_desc (F.map (mult 2))
    (F.map (mult 3) ≫ cokernel.π (F.map (mult 2))) (by simp [mult])
  have hv := congrArg (fun f => f.hom 1) (congrArg (fun f => f ≫ reader) h)
  simpa only [forgottenScalarMap, reader, Category.assoc, cokernel.π_desc] using hv

private def U (n : ℤ) : Subobject Z :=
  (ModuleCat.subobjectModule Z).symm (LinearMap.range (mult n).hom)
private def Zs (i : Fin 2) : Subobject Z := U (if i = 0 then 2 else 3)
private def Bs (j : Fin 2) : Subobject Z := U (if j = 0 then 24 else 36)

example : (Functor.preservedIntersectionIso F (fun i => (Zs i : C))
      (fun i => (Zs i).arrow)).hom ≫
      (Subobject.arrowIntersection (fun i => F.obj (Zs i : C))
        (fun i => F.map (Zs i).arrow)).arrow =
    F.map (Subobject.arrowIntersection (fun i => (Zs i : C)) (fun i => (Zs i).arrow)).arrow :=
  Functor.preservedIntersectionIso_base F _ _

example : (Functor.preservedFamilySumIso F (fun j => (Bs j : C))
      (fun j => (Bs j).arrow)).hom ≫
      (Subobject.arrowSum (fun j => F.obj (Bs j : C))
        (fun j => F.map (Bs j).arrow)).arrow =
    F.map (Subobject.arrowSum (fun j => (Bs j : C)) (fun j => (Bs j).arrow)).arrow :=
  Functor.preservedFamilySumIso_arrow F _ _

end MathlibExtTest.ForgetfulFamilyTransport
