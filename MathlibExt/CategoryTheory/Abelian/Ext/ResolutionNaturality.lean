/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.LinearDualHomology
public import Mathlib.CategoryTheory.Abelian.Ext

/-!
# First-variable naturality of the projective Ext comparison

An augmentation-compatible map between two projective resolutions induces
the actual precomposition map of their positive Hom cochain complexes.
The native comparison to first-variable Ext intertwines this map with
the original contravariant Ext map. The proof keeps both the right-opposite
linear Yoneda functor and the native opposite homology isomorphism.

No special resolution, termwise freeness, coefficient projectivity or
desired comparison is assumed. The preliminary chain maps and their dual
coordinates require no enough-projectives assumption.
-/

@[expose] public section
noncomputable section

universe r u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace ChainComplex

variable (R : Type r) [Ring R] (C : Type u) [Category.{v} C]
  [Abelian C] [Linear R C] (M : C)

/-- Precomposition by an actual chain map on positive linear Yoneda
cochains. -/
def linearYonedaMap {K Q : ChainComplex C ℕ} (f : K ⟶ Q) :
    Q.linearYonedaObj R M ⟶ K.linearYonedaObj R M :=
  (HomologicalComplex.unopFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ)).map
    (Quiver.Hom.op
      (((((linearYoneda R C).obj M).rightOp).mapHomologicalComplex
        (ComplexShape.down ℕ)).map f))

@[simp] theorem linearYonedaMap_f_apply {K Q : ChainComplex C ℕ}
    (f : K ⟶ Q) (n : ℕ) (a : Q.X n ⟶ M) :
    ((linearYonedaMap R C M f).f n).hom a = f.f n ≫ a := rfl

/-- The native positive Hom cochains have the actual opposite-complex
dual model, with identity Hom coordinates in every degree. -/
def linearYonedaObjIsoDual (K : ChainComplex C ℕ) :
    K.linearYonedaObj R M ≅
      HomologicalComplex.linearDualComplex R C M (ComplexShape.down ℕ) K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (by intro _ _ _; rfl)

/-- The two native Hom-complex models agree under every original chain
map, without changing the positive precomposition differential. -/
@[reassoc] theorem linearYonedaObjIsoDual_naturality
    {K Q : ChainComplex C ℕ} (f : K ⟶ Q) :
    linearYonedaMap R C M f ≫ (linearYonedaObjIsoDual R C M K).hom =
      (linearYonedaObjIsoDual R C M Q).hom ≫
        HomologicalComplex.linearDualMap R C M (ComplexShape.down ℕ) f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  rfl

@[simp] theorem linearYonedaMap_id (K : ChainComplex C ℕ) :
    linearYonedaMap R C M (𝟙 K) = 𝟙 (K.linearYonedaObj R M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  simp

@[simp] theorem linearYonedaMap_comp
    {K Q T : ChainComplex C ℕ} (f : K ⟶ Q) (g : Q ⟶ T) :
    linearYonedaMap R C M (f ≫ g) =
      linearYonedaMap R C M g ≫ linearYonedaMap R C M f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  simp only [HomologicalComplex.comp_f, linearYonedaMap_f_apply, ModuleCat.comp_apply,
    Category.assoc]

end ChainComplex

namespace CategoryTheory.ProjectiveResolution

variable (R : Type r) [Ring R] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear R C] [EnoughProjectives C]
  {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {f : X ⟶ Y} (φ : Hom P Q f) (M : C) (n : ℕ)

/-- First-variable naturality of the actual projective Ext comparison.
Every compatible resolution map gives the same native Ext map. -/
@[reassoc] theorem isoExt_naturality_resolution :
    ((_root_.Ext R C n).map f.op).app M ≫ (P.isoExt (R := R) n M).hom =
      (Q.isoExt (R := R) n M).hom ≫
        HomologicalComplex.homologyMap (ChainComplex.linearYonedaMap R C M φ.hom) n := by
  let F := ((linearYoneda R C).obj M).rightOp
  let KP := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let KQ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  let eP := P.isoLeftDerivedObj F n
  let eQ := Q.isoLeftDerivedObj F n
  let uP : (P.complex.linearYonedaObj R M).homology n ≅ unop (KP.homology n) :=
    HomologicalComplex.homologyUnop KP n
  let uQ : (Q.complex.linearYonedaObj R M).homology n ≅ unop (KQ.homology n) :=
    HomologicalComplex.homologyUnop KQ n
  let a := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom
  let b := ChainComplex.linearYonedaMap R C M φ.hom
  have hφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have hL : ((F.leftDerived n).map f).unop ≫ eP.inv.unop =
      eQ.inv.unop ≫ (HomologicalComplex.homologyMap a n).unop := by
    simpa only [unop_comp] using congrArg Quiver.Hom.unop
      (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ.hom hφ F n)
  have hU : uQ.hom ≫ (HomologicalComplex.homologyMap a n).unop =
      HomologicalComplex.homologyMap b n ≫ uP.hom := by
    exact congrArg Quiver.Hom.unop
      (HomologicalComplex.homologyOp_hom_naturality b n)
  have hUinv : (HomologicalComplex.homologyMap a n).unop ≫ uP.inv =
      uQ.inv ≫ HomologicalComplex.homologyMap b n := by
    have h := congrArg (fun q => uQ.inv ≫ q ≫ uP.inv) hU
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      using h
  change ((F.leftDerived n).map f).unop ≫ (eP.inv.unop ≫ uP.inv) =
    (eQ.inv.unop ≫ uQ.inv) ≫ HomologicalComplex.homologyMap b n
  rw [← Category.assoc, hL, Category.assoc, hUinv]
  simp only [Category.assoc]

end CategoryTheory.ProjectiveResolution
