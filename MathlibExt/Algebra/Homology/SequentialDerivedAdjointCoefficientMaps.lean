/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointComparison
public import MathlibExt.Algebra.Homology.DerivedComposedCoefficientMaps

/-!
# Coefficient-natural sequential derived right-adjoint comparisons

An original natural transformation between the two right coefficient
functors commutes with the native ordinary limit.post maps, by their exact
coordinate formulas. Mapping that equation into actual cochain complexes
gives the original coefficient-limit square.

The two native composed-unit coefficient factors and the earned comparison
unit factor then prove naturality of the actual derived Rlim comparison.
Both right coefficient functors have exact left adjoints. The resulting
square uses their original native derived transformations; no desired
coefficient square or output equivalence is supplied as an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialDerivedAdjointCoefficientMaps

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L L' : D ⥤ C} {F G : C ⥤ D} [L.Additive] [L'.Additive] [F.Additive] [G.Additive]
  (adjF : L ⊣ F) (adjG : L' ⊣ G)
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance
local instance : PreservesFiniteLimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteLimits
local instance : PreservesFiniteColimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteColimits

def systemsMap (τ : F ⟶ G) : SequentialDerivedAdjointComparison.sysF (F := F) ⟶
    SequentialDerivedAdjointComparison.sysF (F := G) :=
  (Functor.whiskeringRight ℕᵒᵖ C D).map τ

/-- The actual ordinary coefficient-limit square follows from the native
limit coordinates and the original coefficient transformation. -/
@[reassoc]
theorem limit_coefficient_square (τ : F ⟶ G) :
    (SequentialAdjointModelData.limitIso adjF).hom ≫
        Functor.whiskerRight (systemsMap τ) (SequentialDerivedAdjointComparison.limD (D := D)) =
      Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ ≫
        (SequentialAdjointModelData.limitIso adjG).hom := by
  ext A
  apply limit.hom_ext
  intro n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc]
  change limit.post A F ≫ limMap (Functor.whiskerLeft A τ) ≫ limit.π (A ⋙ G) n =
    τ.app (limit A) ≫ limit.post A G ≫ limit.π (A ⋙ G) n
  rw [Category.assoc, limMap_π, ← Category.assoc, limit.post_π,
    Category.assoc, limit.post_π]
  exact τ.naturality (limit.π A n)

/-- Actual prolongation and native Q carry the original limit square to
the exact cochain coefficient square used by the derived units. -/
@[reassoc]
theorem strict_coefficient_square (τ : F ⟶ G) (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (SequentialDerivedAdjointComparison.strictCoefficientIso adjF).hom.app I ≫
        DerivedCategory.Q.map
          (((Functor.whiskerRight (systemsMap τ) (SequentialDerivedAdjointComparison.limD (D := D)))
            .mapHomologicalComplex (ComplexShape.up ℤ)).app I) =
      DerivedCategory.Q.map
          (((Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ)
            .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (SequentialDerivedAdjointComparison.strictCoefficientIso adjG).hom.app I := by
  have h := congrArg
    (fun α => (α.mapHomologicalComplex (ComplexShape.up ℤ)).app I)
    (limit_coefficient_square adjF adjG τ)
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at h
  simpa only [Functor.map_comp] using congrArg (fun f => DerivedCategory.Q.map f) h

local instance left_isRightDerived :
    (SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
      SequentialDerivedAdjointComparison.RF (F := F)).IsRightDerivedFunctor
      (SequentialDerivedAdjointComparison.leftUnit (F := F))
      (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) := by
  change (UnboundedRightDerivedComposition.compound
    (SequentialDerivedAdjointComparison.limC (C := C)) F).IsRightDerivedFunctor _ _
  exact AdjointDerivedComposition.compound_isRightDerived
    (SequentialAdjointModelData.limitAdjunction (C := C)) F

/-- Native uniqueness and the original inner/outer coefficient unit
factors earn the actual derived Rlim coefficient square. -/
@[reassoc]
theorem comparison_coefficient_naturality (τ : F ⟶ G) :
    (SequentialDerivedAdjointComparison.comparison adjF).hom ≫
        Functor.whiskerRight (UnboundedRightDerivedNatTrans.map (systemsMap τ))
          (SequentialDerivedAdjointComparison.RlimD (D := D)) =
      Functor.whiskerLeft (SequentialDerivedAdjointComparison.RlimC (C := C))
          (UnboundedRightDerivedNatTrans.map τ) ≫
        (SequentialDerivedAdjointComparison.comparison adjG).hom := by
  apply (SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
    SequentialDerivedAdjointComparison.RF (F := F)).rightDerived_ext
      (SequentialDerivedAdjointComparison.leftUnit (F := F))
      (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
      (SequentialDerivedAdjointComparison.RsysF (F := G) ⋙
        SequentialDerivedAdjointComparison.RlimD (D := D))
  ext I
  change (SequentialDerivedAdjointComparison.leftUnit (F := F)).app I ≫
      ((SequentialDerivedAdjointComparison.comparison adjF).hom.app (DerivedCategory.Q.obj I) ≫
        (SequentialDerivedAdjointComparison.RlimD (D := D)).map
          ((UnboundedRightDerivedNatTrans.map (systemsMap τ)).app (DerivedCategory.Q.obj I))) = _
  calc
    _ = ((SequentialDerivedAdjointComparison.strictCoefficientIso adjF).hom.app I ≫
        (SequentialDerivedAdjointComparison.rightUnit (F := F)).app I) ≫
        (SequentialDerivedAdjointComparison.RlimD (D := D)).map
          ((UnboundedRightDerivedNatTrans.map (systemsMap τ)).app (DerivedCategory.Q.obj I)) := by
      rw [← Category.assoc]
      exact congrArg (fun f => f ≫ _) (NatTrans.congr_app
        (SequentialDerivedAdjointComparison.unit_factor adjF) I)
    _ = (SequentialDerivedAdjointComparison.strictCoefficientIso adjF).hom.app I ≫
        (DerivedCategory.Q.map
          (((Functor.whiskerRight (systemsMap τ) (SequentialDerivedAdjointComparison.limD (D := D)))
            .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
          (SequentialDerivedAdjointComparison.rightUnit (F := G)).app I) := by
      rw [Category.assoc, DerivedComposedCoefficientMaps.inner_unit_factor]
    _ = (DerivedCategory.Q.map
          (((Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ)
            .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (SequentialDerivedAdjointComparison.strictCoefficientIso adjG).hom.app I) ≫
          (SequentialDerivedAdjointComparison.rightUnit (F := G)).app I := by
      rw [← Category.assoc, strict_coefficient_square]
    _ = DerivedCategory.Q.map
          (((Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ)
            .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        ((SequentialDerivedAdjointComparison.leftUnit (F := G)).app I ≫
          (SequentialDerivedAdjointComparison.comparison adjG).hom.app (DerivedCategory.Q.obj I)) := by
      rw [Category.assoc, ← NatTrans.congr_app (SequentialDerivedAdjointComparison.unit_factor adjG) I]
    _ = _ := by
      rw [← Category.assoc, ← DerivedComposedCoefficientMaps.outer_unit_factor] <;>
        simp only [Category.assoc]

end CochainComplex.SequentialDerivedAdjointCoefficientMaps
