/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHModelStructure
public import MathlibExt.Topology.Category.CGWH.Products
public import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# The actual CGWH product in the weak-homotopy localization

The original model makes every CGWH space fibrant. Products of the original trivial fibrations
are trivial fibrations, by the two actual lifting problems. Fibrant Brown factorization then
proves weak preservation for all pairs of native CGWH maps, not just geometric images.
The binary product functor and both projections descend, without a product universal property
in the localization being assumed.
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

private theorem liftsAgainst_prod {A B X Y X' Y' : CGWH.{u, v}} (i : A ⟶ B)
    (f : X ⟶ Y) (g : X' ⟶ Y') (hf : HasLiftingProperty i f) (hg : HasLiftingProperty i g) :
    HasLiftingProperty i (Limits.prod.map f g) := by
  refine ⟨fun {a b} sq => ?_⟩
  have hfSq : CommSq (a ≫ Limits.prod.fst) i f (b ≫ Limits.prod.fst) := by
    constructor
    simpa only [Category.assoc, Limits.prod.map_fst] using
      congrArg (fun k => k ≫ (Limits.prod.fst : Y ⨯ Y' ⟶ Y)) sq.w
  have hgSq : CommSq (a ≫ Limits.prod.snd) i g (b ≫ Limits.prod.snd) := by
    constructor
    simpa only [Category.assoc, Limits.prod.map_snd] using
      congrArg (fun k => k ≫ (Limits.prod.snd : Y ⨯ Y' ⟶ Y')) sq.w
  let _ : hfSq.HasLift := hf.sq_hasLift hfSq
  let _ : hgSq.HasLift := hg.sq_hasLift hgSq
  refine CommSq.HasLift.mk' ⟨Limits.prod.lift hfSq.lift hgSq.lift, ?_, ?_⟩
  · apply Limits.prod.hom_ext <;> simp only [Category.assoc, Limits.prod.lift_fst,
      Limits.prod.lift_snd, CommSq.fac_left]
  · apply Limits.prod.hom_ext <;> simp only [Category.assoc, Limits.prod.map_fst,
      Limits.prod.map_snd, Limits.prod.lift_fst_assoc, Limits.prod.lift_snd_assoc, CommSq.fac_right]

/-- The original product of two native trivial fibrations remains a trivial fibration. -/
theorem prod_map_mem_trivialFibrations {X Y X' Y' : CGWH.{u, v}} (f : X ⟶ Y) (g : X' ⟶ Y')
    (hf : trivialFibrations CGWH.{u, v} f) (hg : trivialFibrations CGWH.{u, v} g) :
    trivialFibrations CGWH.{u, v} (Limits.prod.map f g) := by
  rw [← rlp_eq_of_wfs (cofibrations CGWH.{u, v}) (trivialFibrations CGWH.{u, v})]
  intro A B i hi
  exact liftsAgainst_prod i f g (hasLiftingProperty_of_wfs i f hi hf)
    (hasLiftingProperty_of_wfs i g hi hg)

private theorem map_weak_of_trivialFibrations (G : CGWH.{u, v} ⥤ CGWH.{u, v})
    (hG : trivialFibrations CGWH.{u, v} ≤ (trivialFibrations CGWH.{u, v}).inverseImage G)
    {X Y : CGWH.{u, v}} (f : X ⟶ Y) (hf : W f) : W (G.map f) := by
  let _ := CGWH.modelCategory.allObjectsFibrant X
  let _ := CGWH.modelCategory.allObjectsFibrant Y
  let _ : WeakEquivalence f := (CGWH.modelCategory.weakEquivalence_iff f).mpr hf
  let h : FibrantBrownFactorization f := Classical.choice inferInstance
  have hp := (hG _ (mem_trivialFibrations h.p)).2
  have hr := (hG _ (mem_trivialFibrations h.r)).2
  have hcomp : weakEquivalences CGWH.{u, v} (G.map h.i ≫ G.map h.r) := by
    rw [← G.map_comp, h.i_r, G.map_id]
    exact (weakEquivalences CGWH.{u, v}).id_mem _
  have hi := (weakEquivalences CGWH.{u, v}).of_postcomp _ _ hr hcomp
  change weakEquivalences CGWH.{u, v} (G.map f)
  rw [← h.fac, G.map_comp]
  exact (weakEquivalences CGWH.{u, v}).comp_mem _ _ hi hp

/-- The literal CGWH product preserves a pair of native weak homotopy equivalences. -/
theorem prod_map_mem_weakHomotopyEquivalences {X Y X' Y' : CGWH.{u, v}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (hf : W f) (hg : W g) : W (Limits.prod.map f g) := by
  have h₁ : W (Limits.prod.map f (𝟙 X')) :=
    map_weak_of_trivialFibrations ((Limits.prod.functor : CGWH.{u, v} ⥤ _).flip.obj X')
      (fun _ _ p hp => prod_map_mem_trivialFibrations p (𝟙 X') hp
        ((trivialFibrations CGWH.{u, v}).id_mem X')) f hf
  have h₂ : W (Limits.prod.map (𝟙 Y) g) :=
    map_weak_of_trivialFibrations ((Limits.prod.functor : CGWH.{u, v} ⥤ _).obj Y)
      (fun _ _ p hp => prod_map_mem_trivialFibrations (𝟙 Y) p
        ((trivialFibrations CGWH.{u, v}).id_mem Y) hp) g hg
  have h := (weakEquivalences CGWH.{u, v}).comp_mem _ _ h₁ h₂
  rwa [Limits.prod.map_map, Category.comp_id, Category.id_comp] at h

/-- The point-set bifunctor with the original binary product on objects and maps. -/
def pointSetProduct : CGWH.{u, v} × CGWH.{u, v} ⥤ CGWH.{u, v} where
  obj X := X.1 ⨯ X.2
  map f := Limits.prod.map f.1 f.2
  map_id X := by apply Limits.prod.hom_ext <;> simp
  map_comp f g := by apply Limits.prod.hom_ext <;> simp

/-- The original first product projection. -/
def pointSetProductFst : pointSetProduct.{u, v} ⟶ CategoryTheory.Prod.fst _ _ where
  app _ := Limits.prod.fst
  naturality := fun _ _ f => Limits.prod.map_fst f.1 f.2

/-- The original second product projection. -/
def pointSetProductSnd : pointSetProduct.{u, v} ⟶ CategoryTheory.Prod.snd _ _ where
  app _ := Limits.prod.snd
  naturality := fun _ _ f => Limits.prod.map_snd f.1 f.2

variable {D : Type uD} [Category.{vD} D] (loc : CGWH.{u, v} ⥤ D)
  [loc.IsLocalization (W : MorphismProperty CGWH.{u, v})]

local instance : (W : MorphismProperty CGWH.{u, v}).ContainsIdentities :=
  inferInstanceAs ((weakEquivalences CGWH.{u, v}).ContainsIdentities)

/-- The exact point-set product composed with localization inverts pairs from the native class. -/
theorem pointSetProduct_inverts : ((W).prod (W)).IsInvertedBy (pointSetProduct ⋙ loc) :=
  fun _ _ f hf => Localization.inverts loc W _
    (prod_map_mem_weakHomotopyEquivalences f.1 f.2 hf.1 hf.2)

/-- The actual binary product of CGWH descends as a bifunctor to the weak localization. -/
abbrev localizedPointSetProduct : D × D ⥤ D :=
  Localization.lift (pointSetProduct ⋙ loc) (pointSetProduct_inverts loc) (loc.prod loc)

/-- The canonical localization factorization of the literal point-set product. -/
abbrev localizedPointSetProductFac :
    loc.prod loc ⋙ localizedPointSetProduct loc ≅ pointSetProduct ⋙ loc :=
  Localization.fac _ (pointSetProduct_inverts loc) (loc.prod loc)

/-- In the exact product charts the descended map is localization of the original product map. -/
theorem localizedPointSetProduct_map_chart {X Y X' Y' : CGWH.{u, v}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (localizedPointSetProduct loc).map
        ((loc.map f, loc.map g) : (loc.obj X, loc.obj Y) ⟶ (loc.obj X', loc.obj Y')) ≫
      (localizedPointSetProductFac loc).hom.app (X', Y') =
    (localizedPointSetProductFac loc).hom.app (X, Y) ≫ loc.map (Limits.prod.map f g) :=
  (localizedPointSetProductFac loc).hom.naturality ((f, g) : (X, Y) ⟶ (X', Y'))

noncomputable local instance firstProjectionLifting :
    Localization.Lifting (loc.prod loc) ((W).prod (W))
      (CategoryTheory.Prod.fst CGWH.{u, v} CGWH.{u, v} ⋙ loc) (CategoryTheory.Prod.fst _ _) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

noncomputable local instance secondProjectionLifting :
    Localization.Lifting (loc.prod loc) ((W).prod (W))
      (CategoryTheory.Prod.snd CGWH.{u, v} CGWH.{u, v} ⋙ loc) (CategoryTheory.Prod.snd _ _) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

/-- The descended first projection, without a product universal property. -/
def localizedPointSetProductFst : localizedPointSetProduct loc ⟶ CategoryTheory.Prod.fst D D :=
  Localization.liftNatTrans (loc.prod loc) ((W).prod (W)) _ _ _ _
    (Functor.whiskerRight pointSetProductFst loc)

/-- The descended second projection, without a product universal property. -/
def localizedPointSetProductSnd : localizedPointSetProduct loc ⟶ CategoryTheory.Prod.snd D D :=
  Localization.liftNatTrans (loc.prod loc) ((W).prod (W)) _ _ _ _
    (Functor.whiskerRight pointSetProductSnd loc)

/-- On original objects the first projection is the selected CGWH projection through the chart. -/
theorem localizedPointSetProductFst_app (X Y : CGWH.{u, v}) :
    (localizedPointSetProductFst loc).app (loc.obj X, loc.obj Y) =
      (localizedPointSetProductFac loc).hom.app (X, Y) ≫ loc.map Limits.prod.fst := by
  have h := Localization.liftNatTrans_app (loc.prod loc) ((W).prod (W))
    (pointSetProduct ⋙ loc) (CategoryTheory.Prod.fst _ _ ⋙ loc)
    (localizedPointSetProduct loc) (CategoryTheory.Prod.fst D D)
    (Functor.whiskerRight pointSetProductFst loc) (X, Y)
  change (localizedPointSetProductFst loc).app (loc.obj X, loc.obj Y) =
    (localizedPointSetProductFac loc).hom.app (X, Y) ≫ loc.map Limits.prod.fst ≫ 𝟙 _ at h
  exact h.trans (congrArg (fun k => (localizedPointSetProductFac loc).hom.app (X, Y) ≫ k)
    (Category.comp_id _))

/-- On original objects the second projection is the selected CGWH projection through the chart. -/
theorem localizedPointSetProductSnd_app (X Y : CGWH.{u, v}) :
    (localizedPointSetProductSnd loc).app (loc.obj X, loc.obj Y) =
      (localizedPointSetProductFac loc).hom.app (X, Y) ≫ loc.map Limits.prod.snd := by
  have h := Localization.liftNatTrans_app (loc.prod loc) ((W).prod (W))
    (pointSetProduct ⋙ loc) (CategoryTheory.Prod.snd _ _ ⋙ loc)
    (localizedPointSetProduct loc) (CategoryTheory.Prod.snd D D)
    (Functor.whiskerRight pointSetProductSnd loc) (X, Y)
  change (localizedPointSetProductSnd loc).app (loc.obj X, loc.obj Y) =
    (localizedPointSetProductFac loc).hom.app (X, Y) ≫ loc.map Limits.prod.snd ≫ 𝟙 _ at h
  exact h.trans (congrArg (fun k => (localizedPointSetProductFac loc).hom.app (X, Y) ≫ k)
    (Category.comp_id _))

end CGWH
