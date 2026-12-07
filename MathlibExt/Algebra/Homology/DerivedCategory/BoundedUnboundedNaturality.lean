/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Naturality of bounded-to-total right derivation

In a Grothendieck abelian source category, a natural transformation of
additive functors induces transformations on both bounded-below and total
right derived functors. The comparison determined by their universal
units commutes with these transformations.

For Hom functors, precomposition in the Hom source is such a natural
transformation. A coefficient map is instead a morphism of the argument
of the derived functor. Both actions therefore pass through the same
unit-compatible comparison, without exactness of the Hom functor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD wC wD w

namespace CategoryTheory.BoundedUnboundedNaturality

variable {C : Type uC} {D : Type uD}
  [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]

private abbrev T (F : C ⥤ D) [F.Additive] :=
  F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

private abbrev RF (F : C ⥤ D) [F.Additive] :=
  (T F).totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))

private abbrev unit (F : C ⥤ D) [F.Additive] :=
  (T F).totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))

variable {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The transformation on total right derived functors is the descent of
the transformation on homotopy complexes through their universal units. -/
def totalMap (τ : F ⟶ G) : RF F ⟶ RF G :=
  rightDerivedNatTrans (RF F) (RF G) (unit F) (unit G)
    (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (τ.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)

private theorem included_homotopy_map (τ : F ⟶ G) (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := D)).map
        (DerivedCategory.Plus.Qh.map (τ.mapHomotopyCategoryPlus.app K)) =
      DerivedCategory.Qh.map
        ((τ.mapHomotopyCategory (.up ℤ)).app ((HomotopyCategory.Plus.ι C).obj K)) := rfl

/-- The canonical bounded-to-total comparison commutes with the transformation
induced by any natural transformation of additive coefficient functors. -/
@[reassoc]
theorem comparison_naturality (τ : F ⟶ G) :
    whiskerRight τ.rightDerivedFunctorPlus DerivedCategory.Plus.ι ≫
        G.rightDerivedFunctorPlusTotalIso.hom =
      F.rightDerivedFunctorPlusTotalIso.hom ≫
        whiskerLeft DerivedCategory.Plus.ι (totalMap τ) := by
  apply (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).rightDerived_ext
    F.rightDerivedFunctorPlusInclusionUnit (HomotopyCategory.Plus.quasiIso C)
  ext K
  let L := (HomotopyCategory.Plus.ι C).obj K
  have hb := congrArg (DerivedCategory.Plus.ι (C := D)).map
    (NatTrans.rightDerivedFunctorPlus_fach_app τ K)
  simp only [Functor.map_comp] at hb
  rw [included_homotopy_map] at hb
  have hu := rightDerivedNatTrans_app (RF F) (RF G) (unit F) (unit G)
    (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (τ.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh) L
  change (unit F).app L ≫ (totalMap τ).app (DerivedCategory.Qh.obj L) =
    DerivedCategory.Qh.map ((τ.mapHomotopyCategory (.up ℤ)).app L) ≫ (unit G).app L at hu
  have hf := F.rightDerivedFunctorPlusTotalIso_unit_app K
  have hg := G.rightDerivedFunctorPlusTotalIso_unit_app K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.rightDerivedFunctorPlusInclusionUnit_app]
  change (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫
      (DerivedCategory.Plus.ι (C := D)).map
        (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj K)) ≫
      G.rightDerivedFunctorPlusTotalIso.hom.app (DerivedCategory.Plus.Qh.obj K) =
    (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫
      F.rightDerivedFunctorPlusTotalIso.hom.app (DerivedCategory.Plus.Qh.obj K) ≫
      (totalMap τ).app (DerivedCategory.Qh.obj L)
  calc
    _ = DerivedCategory.Qh.map ((τ.mapHomotopyCategory (.up ℤ)).app L) ≫
        (DerivedCategory.Plus.ι (C := D)).map (G.rightDerivedFunctorPlusUnith.app K) ≫
        G.rightDerivedFunctorPlusTotalIso.hom.app (DerivedCategory.Plus.Qh.obj K) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ G.rightDerivedFunctorPlusTotalIso.hom.app
          (DerivedCategory.Plus.Qh.obj K)) hb
    _ = DerivedCategory.Qh.map ((τ.mapHomotopyCategory (.up ℤ)).app L) ≫
        (unit G).app L := by
      simpa only [Category.assoc] using congrArg
        (fun f => DerivedCategory.Qh.map ((τ.mapHomotopyCategory (.up ℤ)).app L) ≫ f) hg
    _ = (unit F).app L ≫ (totalMap τ).app (DerivedCategory.Qh.obj L) := hu.symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (totalMap τ).app (DerivedCategory.Qh.obj L)) hf.symm

/-- Every integer-degree homology comparison preserves the transformation
induced by a natural transformation of additive functors. -/
theorem comparison_naturality_homology (τ : F ⟶ G)
    (K : DerivedCategory.Plus C) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.Plus.ι (C := D)).map (τ.rightDerivedFunctorPlus.app K)) ≫
      (DerivedCategory.homologyFunctor D n).map
        (G.rightDerivedFunctorPlusTotalIso.hom.app K) =
    (DerivedCategory.homologyFunctor D n).map
        (F.rightDerivedFunctorPlusTotalIso.hom.app K) ≫
      (DerivedCategory.homologyFunctor D n).map ((totalMap τ).app K.obj) := by
  have h := congrArg (DerivedCategory.homologyFunctor D n).map
    (NatTrans.congr_app (comparison_naturality τ) K)
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.map_comp] using h

end CategoryTheory.BoundedUnboundedNaturality
