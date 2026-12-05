/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramTensor
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# The actual localized diagram tensor has its original binary product projections

Descend the original diagonal–tensor adjunction along the localization of diagram pairs.
The right adjoint is the existing tensor bifunctor, and its two projections are the original
pointwise projections in the existing tensor chart.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open scoped CategoryTheory.Prod

namespace SSet.DerivedNativeRealizationTensor

local notation "C" => SimplicialObject SSet
local notation "fstC" => CartesianMonoidalCategory.fst
local notation "sndC" => CartesianMonoidalCategory.snd
local notation "pairC" => CartesianMonoidalCategory.lift

/-- The pointwise diagonal is left adjoint to the original pointwise tensor. -/
def nativeDiagramDiagTensorAdjunction : Functor.diag (SimplicialObject SSet.{v}) ⊣ tensor _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => pairC f.1 f.2
          invFun := fun f => (f ≫ fstC _ _, f ≫ sndC _ _)
          left_inv := fun f => CategoryTheory.Prod.hom_ext
            (CartesianMonoidalCategory.lift_fst f.1 f.2)
            (CartesianMonoidalCategory.lift_snd f.1 f.2)
          right_inv := fun f => CartesianMonoidalCategory.hom_ext _ _
            (CartesianMonoidalCategory.lift_fst _ _) (CartesianMonoidalCategory.lift_snd _ _) }
      homEquiv_naturality_left_symm := fun _ _ =>
        CategoryTheory.Prod.hom_ext (Category.assoc _ _ _) (Category.assoc _ _ _)
      homEquiv_naturality_right := fun f g => by
        apply CartesianMonoidalCategory.hom_ext
        · change pairC (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ fstC _ _ =
            (pairC f.1 f.2 ≫ (g.1 ⊗ₘ g.2)) ≫ fstC _ _
          rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
            CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc]
        · change pairC (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ sndC _ _ =
            (pairC f.1 f.2 ≫ (g.1 ⊗ₘ g.2)) ≫ sndC _ _
          rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
            CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc] }

private theorem nativeDiagramDiagTensorAdjunction_counit (X Y : SimplicialObject SSet.{v}) :
    nativeDiagramDiagTensorAdjunction.counit.app (X, Y) =
      ((fstC X Y, sndC X Y) : (X ⊗ Y, X ⊗ Y) ⟶ (X, Y)) :=
  CategoryTheory.Prod.hom_ext (Category.id_comp _) (Category.id_comp _)

variable [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "L" => tensorLocalization dl
local notation "E" => LocalizedDiagramTensor dl
local notation "muD" => diagramTensorChart dl
local notation "W₂" => diagramWeak.prod diagramWeak
local notation "L₂" => Functor.prod L L

/-- The actual localized tensor chart is an isomorphism of bifunctors. -/
def nativeDiagramTensorFac : (L₂) ⋙ tensor E ≅ tensor _ ⋙ (L) :=
  NatIso.ofComponents (fun X => muD X.1 X.2) (fun f => by
    have h := Functor.Monoidal.map_tensor (L) f.1 f.2
    change (L).map (f.1 ⊗ₘ f.2) = (muD _ _).inv ≫
      ((L).map f.1 ⊗ₘ (L).map f.2) ≫ (muD _ _).hom at h
    change ((L).map f.1 ⊗ₘ (L).map f.2) ≫ (muD _ _).hom =
      (muD _ _).hom ≫ (L).map (f.1 ⊗ₘ f.2)
    rw [h, Iso.hom_inv_id_assoc])

local instance diagramDiagonalSquare :
    CatCommSq (Functor.diag (SimplicialObject SSet.{v})) (L) (L₂) (Functor.diag E) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

local instance diagramTensorSquare :
    CatCommSq (tensor (SimplicialObject SSet.{v})) (L₂) (L) (tensor E) :=
  ⟨(nativeDiagramTensorFac dl).symm⟩

/-- The actual diagonal is left adjoint to the existing localized diagram tensor. -/
def nativeLocalizedDiagTensorAdjunction : Functor.diag E ⊣ tensor E :=
  nativeDiagramDiagTensorAdjunction.localization (L) diagramWeak (L₂) W₂
    (Functor.diag E) (tensor E)

local notation "adj" => nativeLocalizedDiagTensorAdjunction dl

/-- The first localized projection is the first component of the descended counit. -/
def nativeLocalizedDiagramFst : tensor E ⟶ CategoryTheory.Prod.fst E E :=
  Functor.whiskerRight (adj).counit (CategoryTheory.Prod.fst E E)

/-- The second localized projection is the second component of the descended counit. -/
def nativeLocalizedDiagramSnd : tensor E ⟶ CategoryTheory.Prod.snd E E :=
  Functor.whiskerRight (adj).counit (CategoryTheory.Prod.snd E E)

/-- Both projections in the actual localized tensor chart are the original pointwise maps. -/
theorem nativeLocalizedDiagram_projections (X Y : SimplicialObject SSet.{v}) :
    ((nativeLocalizedDiagramFst dl).app ((L).obj X, (L).obj Y) =
      (muD X Y).hom ≫ (L).map (fstC X Y)) ∧
    ((nativeLocalizedDiagramSnd dl).app ((L).obj X, (L).obj Y) =
      (muD X Y).hom ≫ (L).map (sndC X Y)) := by
  have h := nativeDiagramDiagTensorAdjunction.localization_counit_app (L) diagramWeak (L₂) W₂
    (Functor.diag E) (tensor E) (X, Y)
  rw [nativeDiagramDiagTensorAdjunction_counit] at h
  constructor
  · have hf := congrArg (fun k => k.1) h
    change (nativeLocalizedDiagramFst dl).app ((L).obj X, (L).obj Y) =
      (muD X Y).hom ≫ 𝟙 _ ≫ (L).map (fstC X Y) at hf
    rw [Category.id_comp] at hf
    exact hf
  · have hs := congrArg (fun k => k.2) h
    change (nativeLocalizedDiagramSnd dl).app ((L).obj X, (L).obj Y) =
      (muD X Y).hom ≫ 𝟙 _ ≫ (L).map (sndC X Y) at hs
    rw [Category.id_comp] at hs
    exact hs

/-- The inverse hom equivalence composes with the two original descended projections. -/
theorem nativeLocalizedDiagTensorAdjunction_homEquiv_symm {Z A B : E} (k : Z ⟶ A ⊗ B) :
    ((adj).homEquiv Z (A, B)).symm k =
      ((k ≫ (nativeLocalizedDiagramFst dl).app (A, B),
        k ≫ (nativeLocalizedDiagramSnd dl).app (A, B)) : (Z, Z) ⟶ (A, B)) := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- The two actual source projections form a binary product cone in the diagram localization. -/
def nativeLocalizedDiagramProductIsLimit (A B : E) :
    IsLimit (BinaryFan.mk ((nativeLocalizedDiagramFst dl).app (A, B))
      ((nativeLocalizedDiagramSnd dl).app (A, B))) := by
  refine BinaryFan.isLimitMk
    (fun s => (adj).homEquiv s.pt (A, B) ((s.fst, s.snd) : (s.pt, s.pt) ⟶ (A, B))) ?_ ?_ ?_
  · intro s
    have h := ((adj).homEquiv s.pt (A, B)).symm_apply_apply
      ((s.fst, s.snd) : (s.pt, s.pt) ⟶ (A, B))
    rw [nativeLocalizedDiagTensorAdjunction_homEquiv_symm] at h
    exact congrArg (fun k => k.1) h
  · intro s
    have h := ((adj).homEquiv s.pt (A, B)).symm_apply_apply
      ((s.fst, s.snd) : (s.pt, s.pt) ⟶ (A, B))
    rw [nativeLocalizedDiagTensorAdjunction_homEquiv_symm] at h
    exact congrArg (fun k => k.2) h
  · intro s m hf hs
    apply ((adj).homEquiv s.pt (A, B)).symm.injective
    rw [Equiv.symm_apply_apply, nativeLocalizedDiagTensorAdjunction_homEquiv_symm, hf, hs]

end SSet.DerivedNativeRealizationTensor
