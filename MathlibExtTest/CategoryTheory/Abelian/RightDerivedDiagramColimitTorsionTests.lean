/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Exact derived-diagram colimits with torsion integer modules

The two arrows of an additive-functor cospan act by `2` and `3`.
On `ZMod 6`, they send the nonzero coefficient `2` to `4` and `0`.
Right derivation, evaluation, and exact diagram colimits preserve these actual
coefficient maps, and their comparison commutes with doubling the whole diagram.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace RightDerivedDiagramColimitTorsionTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev B := ModuleCat.of ℤ (ZMod 6)
private abbrev J := WalkingCospan
private abbrev AId := AdditiveFunctor.of (𝟭 C)

private def scalar (k : ℤ) : (𝟭 C) ⟶ (𝟭 C) where
  app X := k • 𝟙 X
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (k : ℤ) • f.hom x = f.hom (k • x)
    simpa only [Int.cast_smul_eq_zsmul] using (f.hom.map_smul k x).symm

private abbrev Phi : J ⥤ (C ⥤+ C) :=
  cospan (ObjectProperty.homMk (scalar 2) : AId ⟶ AId)
    (ObjectProperty.homMk (scalar 3) : AId ⟶ AId)

private def terminalOne : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom
    (fun j => match j with
      | WalkingCospan.left => WalkingCospan.Hom.inl
      | WalkingCospan.right => WalkingCospan.Hom.inr
      | WalkingCospan.one => 𝟙 _)
    (by
      intro j f
      cases j with
      | none => cases f; rfl
      | some j => cases j <;> cases f <;> rfl)

private instance : IsFiltered J := IsFiltered.of_isTerminal J terminalOne

private instance (j : J) : ((RightDerivedColimit.underlying Phi).obj j).Additive := by
  change (Phi.obj j).obj.Additive
  infer_instance

private instance : (colim.obj (Phi ⋙ AdditiveFunctor.forget C C)).Additive := by
  change (colimit (RightDerivedColimit.underlying Phi)).Additive
  exact RightDerivedColimit.underlying_colimit_additive Phi

private abbrev D := RightDerivedDiagram.diagram Phi 0
private abbrev zeroIso := (𝟭 C).rightDerivedZeroIsoSelf
private def y : (D.obj WalkingCospan.left).obj B := zeroIso.inv.app B |>.hom (2 : ZMod 6)

example : ((Phi.map WalkingCospan.Hom.inl).hom.app B).hom (2 : ZMod 6) =
    (4 : ZMod 6) := by
  change (2 : ℤ) • (2 : ZMod 6) = 4
  decide

example : ((Phi.map WalkingCospan.Hom.inr).hom.app B).hom (2 : ZMod 6) =
    (0 : ZMod 6) := by
  change (3 : ℤ) • (2 : ZMod 6) = 0
  decide

example : (zeroIso.hom.app B).hom y = (2 : ZMod 6) :=
  ModuleCat.hom_inv_apply (zeroIso.app B) (2 : ZMod 6)

example : y ≠ 0 := by
  intro h
  have hy := ModuleCat.hom_inv_apply (zeroIso.app B) (2 : ZMod 6)
  change (zeroIso.hom.app B).hom y = (2 : ZMod 6) at hy
  have hv : (2 : ZMod 6) = 0 :=
    hy.symm.trans ((congrArg (zeroIso.hom.app B).hom h).trans
      (zeroIso.hom.app B).hom.map_zero)
  exact (by decide : (2 : ZMod 6) ≠ 0) hv

example : D.map WalkingCospan.Hom.inl =
    NatTrans.rightDerived (Phi.map WalkingCospan.Hom.inl).hom 0 :=
  RightDerivedDiagram.diagram_map Phi 0 WalkingCospan.Hom.inl

example (n : ℕ) :
    Functor.whiskerLeft ((RightDerivedDiagram.flipped Phi).rightDerived n)
        ((evaluation J C).map WalkingCospan.Hom.inl) ≫
        (RightDerivedDiagram.evaluationIso Phi n WalkingCospan.one).hom =
      (RightDerivedDiagram.evaluationIso Phi n WalkingCospan.left).hom ≫
        (RightDerivedDiagram.diagram Phi n).map WalkingCospan.Hom.inl :=
  RightDerivedDiagram.evaluationIso_hom_naturality_index Phi n WalkingCospan.Hom.inl

example :
    (NatTrans.rightDerived
        (colimit.ι (RightDerivedColimit.underlying Phi) WalkingCospan.left) 0).app B ≫
        (RightDerivedColimit.comparison Phi 0).hom.app B =
      (colimit.ι D WalkingCospan.left).app B :=
  congrArg (fun t => t.app B)
    (RightDerivedColimit.rightDerived_ι_comparison_hom Phi 0 WalkingCospan.left)

private def doubleDiagram : Phi ⟶ Phi := (2 : ℤ) • 𝟙 Phi

example : ((doubleDiagram.app WalkingCospan.one).hom.app B).hom (2 : ZMod 6) =
    (4 : ZMod 6) := by
  change (2 : ℤ) • (2 : ZMod 6) = 4
  decide

example (n : ℕ) :
    NatTrans.rightDerived
        (colim.map (Functor.whiskerRight doubleDiagram (AdditiveFunctor.forget C C))) n ≫
        (RightDerivedColimit.comparison Phi n).hom =
      (RightDerivedColimit.comparison Phi n).hom ≫
        colim.map (Functor.whiskerRight doubleDiagram (RightDerivedDiagram.degreeFamily n)) :=
  RightDerivedColimit.comparison_hom_naturality_diagramMap doubleDiagram n

end RightDerivedDiagramColimitTorsionTests
