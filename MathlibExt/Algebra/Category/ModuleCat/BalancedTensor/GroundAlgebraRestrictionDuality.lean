/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundHomAlgebraRestriction
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundResolutionDuality

/-!
# The actual algebra-restriction square of ground dual cochains

An algebra map restricts a left complex and its ground Hom coefficient
module. The resulting Hom cochain map is restriction of each original
algebra-linear morphism followed by the coefficient restriction isomorphism.
On balanced tensor it is the existing scalar-changing map with the actual
right coefficient restriction. Ground tensor–Hom duality intertwines
these maps on original representatives and positive differentials.

Ground injectivity also gives the corresponding native homology square.
The restricted complex is not assumed projective. These cochain and
homology statements require neither flatness of the algebra map nor a
projective coefficient, and apply to actual enveloping algebra maps.
-/

@[expose] public section
noncomputable section

universe uk uA uB v

open CategoryTheory CategoryTheory.Limits MulOpposite Opposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (φ : A →ₐ[k] B) (N : ModuleCat.{max uk uA uB v} Bᵐᵒᵖ)
  (I : ModuleCat.{max uk uA uB v} k)

local notation "NA" => (ModuleCat.restrictScalars φ.op.toRingHom).obj N
local notation "U" => (ModuleCat.restrictScalars φ.toRingHom :
  ModuleCat.{max uk uA uB v} B ⥤ ModuleCat.{max uk uA uB v} A)
local notation "FA" => (functor k A NA :
  ModuleCat.{max uk uA uB v} A ⥤ ModuleCat.{max uk uA uB v} k)
local notation "FB" => (functor k B N :
  ModuleCat.{max uk uA uB v} B ⥤ ModuleCat.{max uk uA uB v} k)

local instance restrictionTensor_additive : FA.Additive := additive k A NA
local instance targetTensor_additive : FB.Additive := additive k B N

variable (P : ChainComplex (ModuleCat.{max uk uA uB v} B) ℕ)

/-- Restrict each original algebra-linear Hom cochain and use the actual
Hom coefficient restriction, retaining positive precomposition. -/
def groundHomAlgebraRestrictionCochainMap :
    P.linearYonedaObj k (rightCoefficientHom k B N I) ⟶
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P).linearYonedaObj k
        (rightCoefficientHom k A NA I) where
  f n := ModuleCat.ofHom
    { toFun := fun a => U.map a ≫ (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom
      map_add' a b := by
        apply ModuleCat.hom_ext
        ext x m
        rfl
      map_smul' r a := by
        apply ModuleCat.hom_ext
        ext x m
        change ((r • a).hom x) m =
          (r • ((U.map a ≫ (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom).hom x)) m
        rw [rightCoefficientHom_ground_smul_apply]
        change (r • a.hom x) m = r • a.hom x m
        exact rightCoefficientHom_ground_smul_apply k B N I r (a.hom x) m }
  comm' i j hij := by
    apply ModuleCat.hom_ext
    ext a
    change U.map (P.d j i) ≫ (U.map a ≫ (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom) =
      U.map (P.d j i ≫ a) ≫ (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom
    rw [Functor.map_comp, Category.assoc]

/-- The coefficient and left-module values are both the original values. -/
@[simp] theorem groundHomAlgebraRestrictionCochainMap_f_apply
    (n : ℕ) (a : P.X n ⟶ rightCoefficientHom k B N I)
    (x : P.X n) (m : NA) :
    (((groundHomAlgebraRestrictionCochainMap k φ N I P).f n).hom a).hom x m = a.hom x m := rfl

/-- The original scalar-changing tensor chain map, with the native
composition comparison identifying tensor of the restricted complex. -/
def groundTensorAlgebraRestrictionChainMap :
    ((FA.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P)) ⟶
        (FB.mapHomologicalComplex (ComplexShape.down ℕ)).obj P :=
  ((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ FA))
      (ComplexShape.down ℕ)).hom.app P) ≫
    (Along.chainNatTrans k φ ((Along.groundRestrictionIso k φ.op).hom.app N).hom
      (fun a m => by rfl)).app P

/-- Ground tensor–Hom cochains intertwine the actual algebra restriction
and scalar-changing tensor maps on original balanced representatives. -/
@[reassoc] theorem groundAlgebraRestrictionDualCochain_square :
    groundHomAlgebraRestrictionCochainMap k φ N I P ≫
        (ChainComplex.linearYonedaObjIsoDual k (ModuleCat.{max uk uA uB v} A)
          (rightCoefficientHom k A NA I) ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P)).hom ≫
        (groundBalancedDualComplexIso k A NA I
          ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P)).hom =
      (ChainComplex.linearYonedaObjIsoDual k (ModuleCat.{max uk uA uB v} B)
        (rightCoefficientHom k B N I) P).hom ≫
      (groundBalancedDualComplexIso k B N I P).hom ≫
      HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA uB v} k) I
        (ComplexShape.down ℕ) (groundTensorAlgebraRestrictionChainMap k φ N P) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (groundBalancedDualEquiv k A NA I (U.obj (P.X n))
      (U.map a ≫ (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom)).hom
        (Along.sourceMk k φ (P.X n) m x) =
    (groundBalancedDualEquiv k B N I (P.X n) a).hom
      ((Along.component k φ ((Along.groundRestrictionIso k φ.op).hom.app N).hom
        (fun b y => by rfl) (P.X n)).hom (Along.sourceMk k φ (P.X n) m x))
  rw [Along.component_mk, groundBalancedDualEquiv_mk, groundBalancedDualEquiv_mk,
    ModuleCat.comp_apply, rightCoefficientHomAlgebraRestrictionIso_hom_apply]

/-- Exact ground dual homology gives the actual algebra-changing
homology square. The restricted left complex is not assumed projective. -/
@[reassoc] theorem groundAlgebraRestrictionDualHomology_square [Injective I] (n : ℕ) :
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA uB v} k) (ComplexShape.up ℕ) n
    let PA := (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P
    let KA := (FA.mapHomologicalComplex (ComplexShape.down ℕ)).obj PA
    let KB := (FB.mapHomologicalComplex (ComplexShape.down ℕ)).obj P
    let eA := ChainComplex.linearYonedaObjIsoDual k (ModuleCat.{max uk uA uB v} A)
      (rightCoefficientHom k A NA I) PA ≪≫ groundBalancedDualComplexIso k A NA I PA
    let eB := ChainComplex.linearYonedaObjIsoDual k (ModuleCat.{max uk uA uB v} B)
      (rightCoefficientHom k B N I) P ≪≫ groundBalancedDualComplexIso k B N I P
    H.map (groundHomAlgebraRestrictionCochainMap k φ N I P) ≫ (H.mapIso eA).hom ≫
        (HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA uB v} k) I
          (ComplexShape.down ℕ) KA n).hom =
      (H.mapIso eB).hom ≫
        (HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA uB v} k) I
          (ComplexShape.down ℕ) KB n).hom ≫
        ((linearYoneda k (ModuleCat.{max uk uA uB v} k)).obj I).map
          (HomologicalComplex.homologyMap (groundTensorAlgebraRestrictionChainMap k φ N P) n).op := by
  dsimp only
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA uB v} k) (ComplexShape.up ℕ) n
  have hC := congrArg H.map (groundAlgebraRestrictionDualCochain_square k φ N I P)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality k
    (ModuleCat.{max uk uA uB v} k) I (ComplexShape.down ℕ)
    (groundTensorAlgebraRestrictionChainMap k φ N P) n
  simp only [Functor.map_comp, Iso.trans_hom] at hC ⊢
  rw [← Category.assoc, ← Category.assoc, hC, Category.assoc, Category.assoc, hD]

end ModuleCat.BalancedTensor
