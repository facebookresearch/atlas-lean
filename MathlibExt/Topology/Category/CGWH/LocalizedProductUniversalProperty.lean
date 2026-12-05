/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedProductCoherence
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# The universal property of the descended CGWH product

The point-set diagonal is left adjoint to the selected binary product. The adjunction descends
along the original weak-homotopy localizations. Its counit is exactly the two previously
constructed projections, giving the universal property for this binary product.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v uD vD

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped CategoryTheory.Prod CGWH.modelCategory

namespace CGWH

local notation "W" => CGWH.weakHomotopyEquivalences

/-- The native diagonal takes a weak equivalence to the pair of the same weak equivalence. -/
theorem pointSetDiag_map_weak {X Y : CGWH.{u, v}} {f : X ⟶ Y} (hf : W f) :
    ((W).prod (W)) ((Functor.diag CGWH.{u, v}).map f) := ⟨hf, hf⟩

/-- The diagonal is left adjoint to the literal selected point-set product. -/
def pointSetDiagProductAdjunction : Functor.diag CGWH.{u, v} ⊣ pointSetProduct.{u, v} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => Limits.prod.lift f.1 f.2
          invFun := fun f => (f ≫ Limits.prod.fst, f ≫ Limits.prod.snd)
          left_inv := fun f => CategoryTheory.Prod.hom_ext
            (Limits.prod.lift_fst f.1 f.2) (Limits.prod.lift_snd f.1 f.2)
          right_inv := fun f => Limits.prod.hom_ext
            (Limits.prod.lift_fst _ _) (Limits.prod.lift_snd _ _) }
      homEquiv_naturality_left_symm := fun _ _ =>
        CategoryTheory.Prod.hom_ext (Category.assoc _ _ _) (Category.assoc _ _ _)
      homEquiv_naturality_right := fun f g => by
        apply Limits.prod.hom_ext
        · change Limits.prod.lift (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ Limits.prod.fst =
            (Limits.prod.lift f.1 f.2 ≫ Limits.prod.map g.1 g.2) ≫ Limits.prod.fst
          rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.map_fst,
            Limits.prod.lift_fst_assoc]
        · change Limits.prod.lift (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ Limits.prod.snd =
            (Limits.prod.lift f.1 f.2 ≫ Limits.prod.map g.1 g.2) ≫ Limits.prod.snd
          rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.map_snd,
            Limits.prod.lift_snd_assoc] }

/-- The point-set unit is the original diagonal into the selected product. -/
theorem pointSetDiagProductAdjunction_unit (X : CGWH.{u, v}) :
    pointSetDiagProductAdjunction.unit.app X = Limits.prod.lift (𝟙 X) (𝟙 X) := rfl

/-- The point-set counit consists of the two selected CGWH projections. -/
theorem pointSetDiagProductAdjunction_counit (X Y : CGWH.{u, v}) :
    pointSetDiagProductAdjunction.counit.app (X, Y) =
      ((Limits.prod.fst, Limits.prod.snd) : (X ⨯ Y, X ⨯ Y) ⟶ (X, Y)) :=
  CategoryTheory.Prod.hom_ext (Category.id_comp _) (Category.id_comp _)

variable {D : Type uD} [Category.{vD} D] (loc : CGWH.{u, v} ⥤ D)
  [loc.IsLocalization (W : MorphismProperty CGWH.{u, v})]

local instance : (W : MorphismProperty CGWH.{u, v}).ContainsIdentities :=
  inferInstanceAs ((weakEquivalences CGWH.{u, v}).ContainsIdentities)

local notation "P" => localizedPointSetProduct loc
local notation "fac" => localizedPointSetProductFac loc

/-- The localized diagonal is the diagonal itself, with the identity factorization. -/
local instance diagonalSq :
    CatCommSq (Functor.diag CGWH.{u, v}) loc (loc.prod loc) (Functor.diag D) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

/-- The square for the right adjoint uses the original `Localization.fac`, in reverse. -/
local instance productSq :
    CatCommSq pointSetProduct (loc.prod loc) loc P := ⟨(fac).symm⟩

/-- The original diagonal–product adjunction descends to the very same binary lift. -/
def localizedDiagProductAdjunction : Functor.diag D ⊣ P :=
  pointSetDiagProductAdjunction.localization loc (W) (loc.prod loc) ((W).prod (W))
    (Functor.diag D) P

local notation "adj" => localizedDiagProductAdjunction loc

/-- On original objects the descended unit is the original diagonal in its product chart. -/
theorem localizedDiagProductAdjunction_unit_chart (X : CGWH.{u, v}) :
    (adj).unit.app (loc.obj X) = loc.map (Limits.prod.lift (𝟙 X) (𝟙 X)) ≫
      (fac).inv.app (X, X) := by
  have h := pointSetDiagProductAdjunction.localization_unit_app loc (W) (loc.prod loc)
    ((W).prod (W)) (Functor.diag D) P X
  rw [pointSetDiagProductAdjunction_unit] at h
  change (adj).unit.app (loc.obj X) = loc.map (Limits.prod.lift (𝟙 X) (𝟙 X)) ≫
    (fac).inv.app (X, X) ≫ (P).map (𝟙 _) at h
  have hmap := (P).map_id ((loc.prod loc).obj (X, X))
  exact h.trans ((congrArg (fun k => loc.map (Limits.prod.lift (𝟙 X) (𝟙 X)) ≫
    (fac).inv.app (X, X) ≫ k) hmap).trans
      (congrArg (fun k => loc.map (Limits.prod.lift (𝟙 X) (𝟙 X)) ≫ k) (Category.comp_id _)))

/-- On original pairs the descended counit consists of the two literal localized projections. -/
theorem localizedDiagProductAdjunction_counit_chart (X Y : CGWH.{u, v}) :
    (adj).counit.app (loc.obj X, loc.obj Y) =
      (((fac).hom.app (X, Y) ≫ loc.map Limits.prod.fst,
        (fac).hom.app (X, Y) ≫ loc.map Limits.prod.snd) :
        ((Functor.diag D).obj ((P).obj (loc.obj X, loc.obj Y))) ⟶ (loc.obj X, loc.obj Y)) := by
  have h := pointSetDiagProductAdjunction.localization_counit_app loc (W) (loc.prod loc)
    ((W).prod (W)) (Functor.diag D) P (X, Y)
  rw [pointSetDiagProductAdjunction_counit] at h
  have hf := congrArg (fun k => k.1) h
  have hg := congrArg (fun k => k.2) h
  apply CategoryTheory.Prod.hom_ext
  · change ((adj).counit.app (loc.obj X, loc.obj Y)).1 =
      (fac).hom.app (X, Y) ≫ 𝟙 _ ≫ loc.map Limits.prod.fst at hf
    rw [Category.id_comp] at hf
    exact hf
  · change ((adj).counit.app (loc.obj X, loc.obj Y)).2 =
      (fac).hom.app (X, Y) ≫ 𝟙 _ ≫ loc.map Limits.prod.snd at hg
    rw [Category.id_comp] at hg
    exact hg

/-- The two already descended projections are the counit, on arbitrary localized pairs. -/
theorem localizedDiagProductAdjunction_counit (A B : D) :
    (adj).counit.app (A, B) =
      (((localizedPointSetProductFst loc).app (A, B),
        (localizedPointSetProductSnd loc).app (A, B)) :
          (Functor.diag D).obj ((P).obj (A, B)) ⟶ (A, B)) := by
  have hf : Functor.whiskerRight (adj).counit (CategoryTheory.Prod.fst D D) =
      localizedPointSetProductFst loc := by
    apply Localization.natTrans_ext (loc.prod loc) ((W).prod (W))
    rintro ⟨X, Y⟩
    exact (congrArg (fun k => k.1)
      (localizedDiagProductAdjunction_counit_chart loc X Y)).trans
        (localizedPointSetProductFst_app loc X Y).symm
  have hg : Functor.whiskerRight (adj).counit (CategoryTheory.Prod.snd D D) =
      localizedPointSetProductSnd loc := by
    apply Localization.natTrans_ext (loc.prod loc) ((W).prod (W))
    rintro ⟨X, Y⟩
    exact (congrArg (fun k => k.2)
      (localizedDiagProductAdjunction_counit_chart loc X Y)).trans
        (localizedPointSetProductSnd_app loc X Y).symm
  exact CategoryTheory.Prod.hom_ext (NatTrans.congr_app hf (A, B)) (NatTrans.congr_app hg (A, B))

/-- Pairing is induced by the descended adjunction, not a new product choice. -/
abbrev localizedPointSetPair {Z A B : D} (f : Z ⟶ A) (g : Z ⟶ B) :
    Z ⟶ (P).obj (A, B) :=
  (adj).homEquiv Z (A, B) ((f, g) : (Z, Z) ⟶ (A, B))

/-- The inverse hom equivalence consists of composing with the two actual projections. -/
theorem localizedDiagProductAdjunction_homEquiv_symm {Z A B : D} (k : Z ⟶ (P).obj (A, B)) :
    ((adj).homEquiv Z (A, B)).symm k =
      ((k ≫ (localizedPointSetProductFst loc).app (A, B),
        k ≫ (localizedPointSetProductSnd loc).app (A, B)) : (Z, Z) ⟶ (A, B)) := by
  rw [Adjunction.homEquiv_counit, localizedDiagProductAdjunction_counit loc A B]
  rfl

/-- The two previously descended arrows form a binary product cone. -/
def localizedPointSetProductIsLimit (A B : D) :
    IsLimit (BinaryFan.mk ((localizedPointSetProductFst loc).app (A, B))
      ((localizedPointSetProductSnd loc).app (A, B))) := by
  refine BinaryFan.isLimitMk (fun s => localizedPointSetPair loc s.fst s.snd) ?_ ?_ ?_
  · intro s
    have h := ((adj).homEquiv s.pt (A, B)).symm_apply_apply
      ((s.fst, s.snd) : (s.pt, s.pt) ⟶ (A, B))
    rw [localizedDiagProductAdjunction_homEquiv_symm] at h
    exact congrArg (fun k => k.1) h
  · intro s
    have h := ((adj).homEquiv s.pt (A, B)).symm_apply_apply
      ((s.fst, s.snd) : (s.pt, s.pt) ⟶ (A, B))
    rw [localizedDiagProductAdjunction_homEquiv_symm] at h
    exact congrArg (fun k => k.2) h
  · intro s m h₁ h₂
    apply ((adj).homEquiv s.pt (A, B)).symm.injective
    rw [Equiv.symm_apply_apply, localizedDiagProductAdjunction_homEquiv_symm, h₁, h₂]

/-- Pairing two localized original arrows is localization of the original selected pairing. -/
theorem localizedPointSetPair_chart {X Y Z : CGWH.{u, v}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    localizedPointSetPair loc (loc.map f) (loc.map g) ≫ (fac).hom.app (X, Y) =
      loc.map (Limits.prod.lift f g) := by
  have h : localizedPointSetPair loc (loc.map f) (loc.map g) =
      loc.map (Limits.prod.lift f g) ≫ (fac).inv.app (X, Y) := by
    apply ((adj).homEquiv (loc.obj Z) (loc.obj X, loc.obj Y)).symm.injective
    rw [Equiv.symm_apply_apply, localizedDiagProductAdjunction_homEquiv_symm]
    apply CategoryTheory.Prod.hom_ext
    · change loc.map f = (loc.map (Limits.prod.lift f g) ≫ (fac).inv.app (X, Y)) ≫
        (localizedPointSetProductFst loc).app (loc.obj X, loc.obj Y)
      rw [localizedPointSetProductFst_app, Category.assoc, Iso.inv_hom_id_app_assoc,
        ← loc.map_comp, Limits.prod.lift_fst]
    · change loc.map g = (loc.map (Limits.prod.lift f g) ≫ (fac).inv.app (X, Y)) ≫
        (localizedPointSetProductSnd loc).app (loc.obj X, loc.obj Y)
      rw [localizedPointSetProductSnd_app, Category.assoc, Iso.inv_hom_id_app_assoc,
        ← loc.map_comp, Limits.prod.lift_snd]
  rw [h, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

section CoherentTensor

open MonoidalCategory

local notation "L" => pointProductLocalization loc
local notation "Dmon" => LocalizedPointProductCategory loc
local notation "tensorLink" => localizedPointSetProductIsoTensor loc

/-- The first projection on the existing coherent tensor, using its comparison with the lift. -/
def localizedPointProductTensorFst (A B : Dmon) : A ⊗ B ⟶ A :=
  (tensorLink).inv.app (A, B) ≫ (localizedPointSetProductFst (L)).app (A, B)

/-- The second projection on the existing coherent tensor, using its comparison with the lift. -/
def localizedPointProductTensorSnd (A B : Dmon) : A ⊗ B ⟶ B :=
  (tensorLink).inv.app (A, B) ≫ (localizedPointSetProductSnd (L)).app (A, B)

/-- No change to the coherent tensor is needed to regard its binary objects as products. -/
def localizedPointProductTensorIsLimit (A B : Dmon) :
    IsLimit (BinaryFan.mk (localizedPointProductTensorFst loc A B)
      (localizedPointProductTensorSnd loc A B)) :=
  (localizedPointSetProductIsLimit (L) A B).ofIsoLimit
    (BinaryFan.ext ((tensorLink).app (A, B)) (by
      change _ = (tensorLink).hom.app (A, B) ≫
        (tensorLink).inv.app (A, B) ≫ (localizedPointSetProductFst (L)).app (A, B)
      exact (Iso.hom_inv_id_app_assoc _ _ _).symm) (by
      change _ = (tensorLink).hom.app (A, B) ≫
        (tensorLink).inv.app (A, B) ≫ (localizedPointSetProductSnd (L)).app (A, B)
      exact (Iso.hom_inv_id_app_assoc _ _ _).symm))

/-- The coherent tensor retains both literal projections in its original monoidal chart. -/
theorem localizedPointProductTensor_projections (X Y : CGWH.{u, v}) :
    (localizedPointProductTensorFst loc ((L).obj X) ((L).obj Y) =
      (localizedPointProductChart loc X Y).hom ≫ (L).map Limits.prod.fst) ∧
    (localizedPointProductTensorSnd loc ((L).obj X) ((L).obj Y) =
      (localizedPointProductChart loc X Y).hom ≫ (L).map Limits.prod.snd) := by
  have h := localizedPointSetProductIsoTensor_chart loc X Y
  have h' : (tensorLink).inv.app ((L).obj X, (L).obj Y) ≫
      (localizedPointSetProductFac (L)).hom.app (X, Y) =
        (localizedPointProductChart loc X Y).hom :=
    (congrArg (fun k => (tensorLink).inv.app ((L).obj X, (L).obj Y) ≫ k) h.symm).trans
      (Iso.inv_hom_id_app_assoc _ _ _)
  constructor
  · rw [localizedPointProductTensorFst, localizedPointSetProductFst_app]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ (L).map (Limits.prod.fst : X ⨯ Y ⟶ X)) h')
  · rw [localizedPointProductTensorSnd, localizedPointSetProductSnd_app]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ (L).map (Limits.prod.snd : X ⨯ Y ⟶ Y)) h')

end CoherentTensor

end CGWH
