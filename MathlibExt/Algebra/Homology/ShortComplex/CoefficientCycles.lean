/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.Functor

/-!
# **Cycle and homology comparisons for coefficient transformations**

Let \(\tau : F \to G\) be a natural transformation between functors that preserve
homology. The induced maps on cycles and homology commute with their canonical
comparisons, the cycle inclusion and the cycle-class projection. These equations
also retain composition and invertible coefficient transformations.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]

/-- The cycle map induced by a coefficient transformation is its canonical conjugate. -/
theorem cyclesMap_mapNatTrans (τ : F ⟶ G) (S : ShortComplex C) :
    cyclesMap (S.mapNatTrans τ) =
      (S.mapCyclesIso F).hom ≫ τ.app S.cycles ≫ (S.mapCyclesIso G).inv :=
  (LeftHomologyMapData.natTransApp S.leftHomologyData τ).cyclesMap_eq

/-- The forward cycle comparisons commute with the induced coefficient map. -/
@[reassoc]
theorem mapCyclesIso_hom_coefficient (τ : F ⟶ G) (S : ShortComplex C) :
    cyclesMap (S.mapNatTrans τ) ≫ (S.mapCyclesIso G).hom =
      (S.mapCyclesIso F).hom ≫ τ.app S.cycles := by
  simp only [cyclesMap_mapNatTrans, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse cycle comparisons commute with the coefficient component on cycles. -/
@[reassoc]
theorem mapCyclesIso_inv_coefficient (τ : F ⟶ G) (S : ShortComplex C) :
    τ.app S.cycles ≫ (S.mapCyclesIso G).inv =
      (S.mapCyclesIso F).inv ≫ cyclesMap (S.mapNatTrans τ) := by
  simp only [cyclesMap_mapNatTrans, Iso.inv_hom_id_assoc]

/-- The mapped cycle-class projection retains the coefficient square on cycles. -/
@[reassoc]
theorem homologyπ_mapNatTrans_comparison (τ : F ⟶ G) (S : ShortComplex C) :
    (S.map F).homologyπ ≫ homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso G).hom =
      (S.mapCyclesIso F).hom ≫ τ.app S.cycles ≫ G.map S.homologyπ := by
  rw [homologyπ_naturality_assoc, homologyπ_comp_mapHomologyIso_hom]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ G.map S.homologyπ) (mapCyclesIso_hom_coefficient τ S)

/-- Vertical coefficient composition gives the composite cycle map. -/
@[reassoc]
theorem cyclesMap_mapNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) (S : ShortComplex C) :
    cyclesMap (S.mapNatTrans (τ ≫ σ)) =
      cyclesMap (S.mapNatTrans τ) ≫ cyclesMap (S.mapNatTrans σ) := by
  have h : S.mapNatTrans (τ ≫ σ) = S.mapNatTrans τ ≫ S.mapNatTrans σ := by
    ext <;> rfl
  rw [h, cyclesMap_comp]

/-- The two coefficient components retain the inverse cycle comparison square. -/
@[reassoc]
theorem mapCyclesIso_inv_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (S : ShortComplex C) :
    τ.app S.cycles ≫ σ.app S.cycles ≫ (S.mapCyclesIso H).inv =
      (S.mapCyclesIso F).inv ≫ cyclesMap (S.mapNatTrans τ) ≫
        cyclesMap (S.mapNatTrans σ) := by
  simpa only [NatTrans.comp_app, cyclesMap_mapNatTrans_comp, Category.assoc] using
    mapCyclesIso_inv_coefficient (τ ≫ σ) S

/-- An invertible coefficient transformation gives the same cycle comparison isomorphism. -/
theorem mapCyclesIso_coefficient_iso (e : F ≅ G) (S : ShortComplex C) :
    (S.mapCyclesIso F) ≪≫ e.app S.cycles =
      (cyclesFunctor D).mapIso (S.mapNatIso e) ≪≫ S.mapCyclesIso G := by
  apply Iso.ext
  change (S.mapCyclesIso F).hom ≫ e.hom.app S.cycles =
    cyclesMap (S.mapNatTrans e.hom) ≫ (S.mapCyclesIso G).hom
  exact (mapCyclesIso_hom_coefficient e.hom S).symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  {κ : Type w} {c : ComplexShape κ}

/-- Degreewise cycle transport commutes with a coefficient transformation. -/
@[reassoc]
theorem mapCyclesIso_inv_coefficient (τ : F ⟶ G) (K : HomologicalComplex C c) (i : κ) :
    τ.app (K.cycles i) ≫ ((K.sc i).mapCyclesIso G).inv =
      ((K.sc i).mapCyclesIso F).inv ≫
        ShortComplex.cyclesMap ((K.sc i).mapNatTrans τ) :=
  ShortComplex.mapCyclesIso_inv_coefficient τ (K.sc i)

/-- Degreewise homology transport commutes with the actual coefficient morphism. -/
@[reassoc]
theorem mapHomologyFunctorIso_inv_coefficient
    (τ : F ⟶ G) (K : HomologicalComplex C c) (i : κ) :
    τ.app (K.homology i) ≫ ((mapHomologyFunctorIso i G).app K).inv =
      ((mapHomologyFunctorIso i F).app K).inv ≫
        homologyMap ((τ.mapHomologicalComplex c).app K) i := by
  exact NatTrans.app_homology_comp_mapHomologyIso_inv τ (K.sc i)

/-- The cycle-class projection of an arbitrary complex retains the coefficient comparison. -/
@[reassoc]
theorem homologyπ_coefficient_comparison
    (τ : F ⟶ G) (K : HomologicalComplex C c) (i : κ) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
        homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
          ((mapHomologyFunctorIso i G).app K).hom =
      ((K.sc i).mapCyclesIso F).hom ≫ τ.app (K.cycles i) ≫ G.map (K.homologyπ i) :=
  ShortComplex.homologyπ_mapNatTrans_comparison τ (K.sc i)

end HomologicalComplex
