/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedSquareFamily
import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedUniversal
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Finite coefficients in Ext-image cokernel families

Exact faithful constant inflation of integer modules into two discrete points
has diagonal image on degree-zero Ext. The first-point identity on `Z/4`
therefore gives an actual nonzero quotient class, read by the difference of
the two evaluations. Multiplication by two is a nonidentity coefficient
transformation: its mixed cospan sends this class to a class read as `2 mod 4`,
which is nonzero before any comparison transport is used.

The actual reduction `Z/4 → Z/2` sends the ordinary class to a class read as
the nonzero reduction map. Swapping the diagram points is an exact target
functor; its constructed functor square sends the original readout to `-1 = 3
mod 4`. That square commutes with uniform multiplication by two and fails to
commute with the first-point coefficient projection. These controls use the
native Ext maps and the included quotient-family interfaces only.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel
open scoped CategoryTheory.Prod

namespace FiniteCoefficientCokernelFamilyTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev V₄ : C := ModuleCat.of ℤ (ZMod 4)
private abbrev V₂ : C := ModuleCat.of ℤ (ZMod 2)
private abbrev I := Discrete (Fin 2)
private abbrev D := I ⥤ C
private abbrev F : C ⥤ D := Functor.const I
private abbrev E (i : Fin 2) : D ⥤ C := (evaluation I C).obj (Discrete.mk i)

private instance : F.Additive where
  map_add {X Y f g} := by
    ext i
    rfl

private instance : HasExt.{1} D := HasExt.standard _

private def projection : F ⟶ F where
  app X := Discrete.natTrans (fun i => if i.as = 0 then 𝟙 X else 0)
  naturality {X Y} f := by
    apply NatTrans.ext
    intro i
    by_cases hi : i.as = 0 <;> simp [hi]

private abbrev σ : F.obj V₄ ⟶ F.obj V₄ := projection.app V₄
private def α : F ⟶ F := (2 : ℤ) • 𝟙 F

private def reduction : V₄ ⟶ V₂ :=
  ModuleCat.ofHom ((ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom.toIntLinearMap)

private theorem reduction_one : reduction.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  change (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)) (1 : ZMod 4) = 1
  exact map_one _

private theorem constant_eval (i : Fin 2) {X Y : C} (z : Ext.{0} X Y 0) :
    (z.mapExactFunctor F : Ext.{1} (F.obj X) (F.obj Y) 0).mapExactFunctor (E i) = z := by
  have h : (z.mapExactFunctor (F ⋙ E i) : Ext.{0} X Y 0) = z := by
    simpa only [Functor.constCompEvaluationObj_hom_app, Ext.comp_mk₀_id,
      Ext.mk₀_id_comp, Ext.id_mapExactFunctor] using
      Ext.mapExactFunctor_comp_mk₀_natTransApp z
        (Functor.constCompEvaluationObj C (Discrete.mk i)).hom
  exact (Ext.comp_mapExactFunctor z F (E i)).symm.trans h

private def difference (X Y : C) :
    Ext.{1} (F.obj X) (F.obj Y) 0 →+ Ext.{0} X Y 0 :=
  (E 0).mapExtAddHom (F.obj X) (F.obj Y) 0 -
    (E 1).mapExtAddHom (F.obj X) (F.obj Y) 0

private theorem difference_source (X Y : C) (z : Ext.{0} X Y 0) :
    difference X Y (z.mapExactFunctor F) = 0 := by
  change (z.mapExactFunctor F).mapExactFunctor (E 0) -
    (z.mapExactFunctor F).mapExactFunctor (E 1) = 0
  rw [constant_eval, constant_eval, sub_self]

private def readOrdinary (X Y : C) : Cokernel F X Y 0 →+ Ext.{0} X Y 0 :=
  desc F X Y 0 (difference X Y) (difference_source X Y)

private theorem α_eval (i : Fin 2) (Y : C) :
    (E i).map (α.app Y) = (2 : ℤ) • 𝟙 Y := by
  rfl

private theorem difference_mixed_source (X Y : C) (z : Ext.{0} X Y 0) :
    difference X Y ((z.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero 0)) = 0 := by
  change ((z.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero 0)).mapExactFunctor (E 0) -
    ((z.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero 0)).mapExactFunctor (E 1) = 0
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    constant_eval, constant_eval, α_eval, α_eval, sub_self]

private def readMixed (X Y : C) : MixedCokernel α X Y 0 →+ Ext.{0} X Y 0 :=
  mixedDesc α X Y 0 (difference X Y) (difference_mixed_source X Y)

private abbrev z : Ext.{1} (F.obj V₄) (F.obj V₄) 0 := Ext.mk₀ σ
private abbrev q : Cokernel F V₄ V₄ 0 := z
private abbrev zα : Ext.{1} (F.obj V₄) (F.obj V₄) 0 :=
  z.comp (Ext.mk₀ (α.app V₄)) (add_zero 0)
private abbrev qα : MixedCokernel α V₄ V₄ 0 := zα

private theorem read_q : readOrdinary V₄ V₄ q = Ext.mk₀ (𝟙 V₄) := by
  rw [readOrdinary, desc_mk]
  change (Ext.mk₀ σ).mapExactFunctor (E 0) - (Ext.mk₀ σ).mapExactFunctor (E 1) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  change Ext.mk₀ (𝟙 V₄) - Ext.mk₀ (0 : V₄ ⟶ V₄) = Ext.mk₀ (𝟙 V₄)
  rw [Ext.mk₀_zero, sub_zero]

private theorem q_nonzero : q ≠ 0 := by
  intro h
  have hv := read_q
  rw [h, (readOrdinary V₄ V₄).map_zero] at hv
  have he : (𝟙 V₄ : V₄ ⟶ V₄) = 0 := (Ext.mk₀_eq_zero_iff _).mp hv.symm
  have h1 := ConcreteCategory.congr_hom he (1 : ZMod 4)
  change (1 : ZMod 4) = 0 at h1
  norm_num at h1

private theorem read_qα : readMixed V₄ V₄ qα = Ext.mk₀ ((2 : ℤ) • 𝟙 V₄) := by
  rw [readMixed, mixedDesc_mk]
  change zα.mapExactFunctor (E 0) - zα.mapExactFunctor (E 1) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, α_eval, α_eval]
  change (Ext.mk₀ (𝟙 V₄)).comp (Ext.mk₀ ((2 : ℤ) • 𝟙 V₄)) (add_zero 0) -
    (Ext.mk₀ (0 : V₄ ⟶ V₄)).comp (Ext.mk₀ ((2 : ℤ) • 𝟙 V₄)) (add_zero 0) = _
  rw [Ext.mk₀_id_comp, Ext.mk₀_zero, Ext.zero_comp, sub_zero]

private theorem qα_nonzero : qα ≠ 0 := by
  intro h
  have hv := read_qα
  rw [h, (readMixed V₄ V₄).map_zero] at hv
  have he : ((2 : ℤ) • 𝟙 V₄ : V₄ ⟶ V₄) = 0 := (Ext.mk₀_eq_zero_iff _).mp hv.symm
  have h1 := ConcreteCategory.congr_hom he (1 : ZMod 4)
  change (2 : ℤ) • (1 : ZMod 4) = 0 at h1
  norm_num at h1

private theorem α_nonidentity : α ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun η => (η.app V₄).app (Discrete.mk (0 : Fin 2))) h
  have h1 := ConcreteCategory.congr_hom hc (1 : ZMod 4)
  change (2 : ℤ) • (1 : ZMod 4) = 1 at h1
  norm_num at h1

private theorem cospan_q : fromLeft α V₄ V₄ 0 q = qα := rfl

private abbrev reduced : Cokernel F V₄ V₂ 0 :=
  ((family F 0).map (Prod.mkHom (𝟙 (Opposite.op V₄)) reduction)).hom q

private theorem read_reduced : readOrdinary V₄ V₂ reduced = Ext.mk₀ reduction := by
  rw [family_map_mk, readOrdinary, desc_mk, F.map_id, Ext.mk₀_id_comp]
  change difference V₄ V₂
    ((Ext.mk₀ σ).comp (Ext.mk₀ (F.map reduction)) (add_zero 0)) = Ext.mk₀ reduction
  rw [Ext.mk₀_comp_mk₀]
  change difference V₄ V₂ (Ext.mk₀ (σ ≫ F.map reduction)) = Ext.mk₀ reduction
  change (Ext.mk₀ (σ ≫ F.map reduction)).mapExactFunctor (E 0) -
    (Ext.mk₀ (σ ≫ F.map reduction)).mapExactFunctor (E 1) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  change Ext.mk₀ reduction - Ext.mk₀ (0 : V₄ ⟶ V₂) = Ext.mk₀ reduction
  rw [Ext.mk₀_zero, sub_zero]

private theorem reduced_nonzero : reduced ≠ 0 := by
  intro h
  have hv := read_reduced
  rw [h, (readOrdinary V₄ V₂).map_zero] at hv
  have he : reduction = 0 := (Ext.mk₀_eq_zero_iff _).mp hv.symm
  have h1 := ConcreteCategory.congr_hom he (1 : ZMod 4)
  rw [reduction_one] at h1
  change (1 : ZMod 2) = 0 at h1
  norm_num at h1

private def swapIndex : I ⥤ I :=
  Discrete.functor (fun i => Discrete.mk ((Equiv.swap (0 : Fin 2) 1) i))
private abbrev B : D ⥤ D := (Functor.whiskeringLeft I I C).obj swapIndex
private def θ : F ⋙ B ≅ 𝟭 C ⋙ F :=
  Functor.constCompWhiskeringLeftIso swapIndex ≪≫ (Functor.leftUnitor F).symm
private abbrev transported : Cokernel F V₄ V₄ 0 :=
  mapSquare F (𝟭 C) B F θ V₄ V₄ 0 q

private theorem θ_inv_eval (i : Fin 2) : (E i).map (θ.inv.app V₄) = 𝟙 V₄ := by
  rfl

private theorem θ_hom_eval (i : Fin 2) : (E i).map (θ.hom.app V₄) = 𝟙 V₄ := by
  rfl

private theorem swap_σ_zero : (E 0).map (B.map σ) = (0 : V₄ ⟶ V₄) := by
  rfl

private theorem swap_σ_one : (E 1).map (B.map σ) = 𝟙 V₄ := by
  rfl

private theorem read_transported : readOrdinary V₄ V₄ transported = -Ext.mk₀ (𝟙 V₄) := by
  rw [mapSquare_mk, readOrdinary, desc_mk, Ext.mapExactFunctor_mk₀]
  change (((Ext.mk₀ (θ.inv.app V₄)).comp (Ext.mk₀ (B.map σ)) (zero_add 0)).comp
    (Ext.mk₀ (θ.hom.app V₄)) (add_zero 0)).mapExactFunctor (E 0) -
    (((Ext.mk₀ (θ.inv.app V₄)).comp (Ext.mk₀ (B.map σ)) (zero_add 0)).comp
      (Ext.mk₀ (θ.hom.app V₄)) (add_zero 0)).mapExactFunctor (E 1) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    θ_inv_eval, θ_inv_eval, θ_hom_eval, θ_hom_eval, swap_σ_zero, swap_σ_one,
    Ext.mk₀_id_comp, Ext.mk₀_id_comp, Ext.comp_mk₀_id, Ext.comp_mk₀_id,
    Ext.mk₀_zero, zero_sub]

private theorem transported_nonzero : transported ≠ 0 := by
  intro h
  have hv := read_transported
  rw [h, (readOrdinary V₄ V₄).map_zero] at hv
  have hi : Ext.mk₀ (𝟙 V₄) = 0 := neg_eq_zero.mp hv.symm
  have he : (𝟙 V₄ : V₄ ⟶ V₄) = 0 := (Ext.mk₀_eq_zero_iff _).mp hi
  have h1 := ConcreteCategory.congr_hom he (1 : ZMod 4)
  change (1 : ZMod 4) = 0 at h1
  norm_num at h1

private theorem missing_square :
    θ.hom ≫ whiskerLeft (𝟭 C) projection ≠ whiskerRight projection B ≫ θ.hom := by
  intro h
  have hc := congrArg (fun η => (E 0).map (η.app V₄)) h
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.id_obj, Functor.map_comp] at hc
  have hp : (E 0).map (projection.app V₄) = 𝟙 V₄ := by rfl
  simp only [θ_hom_eval, hp, swap_σ_zero, Category.id_comp, Category.comp_id, zero_comp] at hc
  have h1 := ConcreteCategory.congr_hom hc (1 : ZMod 4)
  change (1 : ZMod 4) = 0 at h1
  norm_num at h1

private theorem native_mk_read {X Y : C} (f : X ⟶ Y) :
    Ext.addEquiv₀ (Ext.mk₀ f : Ext.{0} X Y 0) = f := by
  change Ext.addEquiv₀ (Ext.addEquiv₀.symm f) = f
  exact AddEquiv.apply_symm_apply _ _

private theorem ordinary_unit_value :
    (Ext.addEquiv₀ (readOrdinary V₄ V₄ q)).hom (1 : ZMod 4) = (1 : ZMod 4) := by
  rw [read_q, native_mk_read]
  exact ConcreteCategory.id_apply (1 : ZMod 4)

private theorem cospan_two_value :
    (Ext.addEquiv₀ (readMixed V₄ V₄ qα)).hom (1 : ZMod 4) = (2 : ZMod 4) := by
  rw [read_qα, native_mk_read]
  change (2 : ℤ) • (1 : ZMod 4) = (2 : ZMod 4)
  norm_num

private theorem transported_three_value :
    (Ext.addEquiv₀ (readOrdinary V₄ V₄ transported)).hom (1 : ZMod 4) = (3 : ZMod 4) := by
  rw [read_transported, ← Ext.mk₀_neg, native_mk_read]
  change -(1 : ZMod 4) = (3 : ZMod 4)
  norm_num

example : F.Faithful ∧ q ≠ 0 ∧ α ≠ 𝟙 F ∧ qα ≠ 0 ∧
    readOrdinary V₄ V₄ q = Ext.mk₀ (𝟙 V₄) ∧
    (Ext.addEquiv₀ (readOrdinary V₄ V₄ q)).hom (1 : ZMod 4) = (1 : ZMod 4) ∧
    fromLeft α V₄ V₄ 0 q = qα ∧
    readMixed V₄ V₄ qα = Ext.mk₀ ((2 : ℤ) • 𝟙 V₄) ∧
    (Ext.addEquiv₀ (readMixed V₄ V₄ qα)).hom (1 : ZMod 4) = (2 : ZMod 4) ∧
    reduction.hom (1 : ZMod 4) = (1 : ZMod 2) ∧ reduced ≠ 0 ∧
    readOrdinary V₄ V₂ reduced = Ext.mk₀ reduction ∧ transported ≠ 0 ∧
    readOrdinary V₄ V₄ transported = -Ext.mk₀ (𝟙 V₄) ∧
    (Ext.addEquiv₀ (readOrdinary V₄ V₄ transported)).hom (1 : ZMod 4) = (3 : ZMod 4) ∧
    (θ.hom ≫ whiskerLeft (𝟭 C) projection ≠ whiskerRight projection B ≫ θ.hom) :=
  ⟨inferInstance, q_nonzero, α_nonidentity, qα_nonzero, read_q, ordinary_unit_value,
    cospan_q, read_qα, cospan_two_value, reduction_one, reduced_nonzero,
    read_reduced, transported_nonzero, read_transported, transported_three_value,
    missing_square⟩

end FiniteCoefficientCokernelFamilyTests
