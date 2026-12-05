/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusNaturality

/-!
# Composition maps for bounded-above left derived functors

For additive `F : C ⥤ D` and `G : D ⥤ E`, the two native derived counits
give a transformation from the composite derived functor to the termwise
application of `F ⋙ G`. Mathlib's left-derived universal property factors it
through `L(F ⋙ G)`. The resulting comparison is natural in actual
transformations of either coefficient functor.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC wC uD vD wD uE vE wE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughProjectives D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The composite derived counit applies `LG` to the actual counit of `LF`,
then applies the counit of `LG` to the termwise `F`-image. -/
@[implicit_reducible]
def leftDerivedFunctorMinusCompCounit :
    DerivedCategory.Minus.Q C ⋙
        (F.leftDerivedFunctorMinus ⋙ G.leftDerivedFunctorMinus) ⟶
      DerivedCategory.LeftDerivedMinus.underived (F ⋙ G) :=
  (Functor.associator (DerivedCategory.Minus.Q C)
    F.leftDerivedFunctorMinus G.leftDerivedFunctorMinus).inv ≫
    Functor.whiskerRight F.leftDerivedFunctorMinusCounit G.leftDerivedFunctorMinus ≫
    (Functor.associator F.mapCochainComplexMinus (DerivedCategory.Minus.Q D)
      G.leftDerivedFunctorMinus).hom ≫
    Functor.whiskerLeft F.mapCochainComplexMinus G.leftDerivedFunctorMinusCounit

/-- The canonical composition map supplied by the left-derived universal
property of the termwise composite coefficient functor. -/
def leftDerivedFunctorMinusComp :
    F.leftDerivedFunctorMinus ⋙ G.leftDerivedFunctorMinus ⟶
      (F ⋙ G).leftDerivedFunctorMinus :=
  (F ⋙ G).leftDerivedFunctorMinus.leftDerivedLift
    (F ⋙ G).leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
    (F.leftDerivedFunctorMinus ⋙ G.leftDerivedFunctorMinus)
    (F.leftDerivedFunctorMinusCompCounit G)

/-- The canonical composition map factors the two actual native counits. -/
@[reassoc]
theorem leftDerivedFunctorMinusComp_fac_app (K : CochainComplex.Minus C) :
    (F.leftDerivedFunctorMinusComp G).app ((DerivedCategory.Minus.Q C).obj K) ≫
        (F ⋙ G).leftDerivedFunctorMinusCounit.app K =
      G.leftDerivedFunctorMinus.map (F.leftDerivedFunctorMinusCounit.app K) ≫
        G.leftDerivedFunctorMinusCounit.app (F.mapCochainComplexMinus.obj K) := by
  unfold leftDerivedFunctorMinusComp
  refine (Functor.leftDerived_fac_app (F ⋙ G).leftDerivedFunctorMinus
    (F ⋙ G).leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
    (F.leftDerivedFunctorMinus ⋙ G.leftDerivedFunctorMinus)
    (F.leftDerivedFunctorMinusCompCounit G) K).trans ?_
  change (𝟙 _ ≫ (G.leftDerivedFunctorMinus.map
    (F.leftDerivedFunctorMinusCounit.app K) ≫ (𝟙 _ ≫
      G.leftDerivedFunctorMinusCounit.app (F.mapCochainComplexMinus.obj K)))) = _
  simp only [Category.id_comp]

variable {F G}

/-- Changing the first coefficient functor commutes with the canonical
composition map, for every actual natural transformation. -/
theorem leftDerivedFunctorMinusComp_naturality_source
    {F' : C ⥤ D} [F'.Additive] (τ : F ⟶ F') :
    Functor.whiskerRight τ.leftDerivedFunctorMinus G.leftDerivedFunctorMinus ≫
        F'.leftDerivedFunctorMinusComp G =
      F.leftDerivedFunctorMinusComp G ≫
        (Functor.whiskerRight τ G).leftDerivedFunctorMinus := by
  refine Functor.leftDerived_ext (F' ⋙ G).leftDerivedFunctorMinus
    (F' ⋙ G).leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
    _ _ _ ?_
  apply NatTrans.ext
  funext K
  let X := (DerivedCategory.Minus.Q C).obj K
  let L := G.leftDerivedFunctorMinus
  let t := τ.leftDerivedFunctorMinus.app X
  let u := (DerivedCategory.LeftDerivedMinus.underivedMap τ).app K
  let v := (DerivedCategory.LeftDerivedMinus.underivedMap
    (Functor.whiskerRight τ G)).app K
  let δ := (Functor.whiskerRight τ G).leftDerivedFunctorMinus.app X
  let cF := F.leftDerivedFunctorMinusCounit.app K
  let cF' := F'.leftDerivedFunctorMinusCounit.app K
  let cG := G.leftDerivedFunctorMinusCounit.app (F.mapCochainComplexMinus.obj K)
  let cG' := G.leftDerivedFunctorMinusCounit.app (F'.mapCochainComplexMinus.obj K)
  let cFG := (F ⋙ G).leftDerivedFunctorMinusCounit.app K
  let cFG' := (F' ⋙ G).leftDerivedFunctorMinusCounit.app K
  let k := (F.leftDerivedFunctorMinusComp G).app X
  let k' := (F'.leftDerivedFunctorMinusComp G).app X
  have ht : t ≫ cF' = cF ≫ u :=
    Functor.leftDerivedNatTrans_app F.leftDerivedFunctorMinus F'.leftDerivedFunctorMinus
      F.leftDerivedFunctorMinusCounit F'.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C)
      (DerivedCategory.LeftDerivedMinus.underivedMap τ) K
  have hu : L.map u ≫ cG' = cG ≫ v :=
    G.leftDerivedFunctorMinusCounit.naturality (τ.mapCochainComplexMinus.app K)
  have hv : δ ≫ cFG' = cFG ≫ v :=
    Functor.leftDerivedNatTrans_app (F ⋙ G).leftDerivedFunctorMinus
      (F' ⋙ G).leftDerivedFunctorMinus (F ⋙ G).leftDerivedFunctorMinusCounit
      (F' ⋙ G).leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
      (DerivedCategory.LeftDerivedMinus.underivedMap (Functor.whiskerRight τ G)) K
  have hk : k ≫ cFG = L.map cF ≫ cG := F.leftDerivedFunctorMinusComp_fac_app G K
  have hk' : k' ≫ cFG' = L.map cF' ≫ cG' := F'.leftDerivedFunctorMinusComp_fac_app G K
  change (L.map t ≫ k') ≫ cFG' = (k ≫ δ) ≫ cFG'
  calc
    _ = L.map t ≫ (k' ≫ cFG') := Category.assoc _ _ _
    _ = L.map t ≫ (L.map cF' ≫ cG') := congrArg (fun f => L.map t ≫ f) hk'
    _ = L.map (t ≫ cF') ≫ cG' := by simp only [Functor.map_comp, Category.assoc]
    _ = L.map (cF ≫ u) ≫ cG' := congrArg (fun f => L.map f ≫ cG') ht
    _ = L.map cF ≫ (L.map u ≫ cG') := by simp only [Functor.map_comp, Category.assoc]
    _ = L.map cF ≫ (cG ≫ v) := congrArg (fun f => L.map cF ≫ f) hu
    _ = (L.map cF ≫ cG) ≫ v := (Category.assoc _ _ _).symm
    _ = (k ≫ cFG) ≫ v := congrArg (fun f => f ≫ v) hk.symm
    _ = k ≫ (cFG ≫ v) := Category.assoc _ _ _
    _ = k ≫ (δ ≫ cFG') := congrArg (fun f => k ≫ f) hv.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- Changing the target coefficient functor commutes with the canonical
composition map. The square uses derived-transformation naturality along
the actual first counit and its native factorization at the mapped complex. -/
theorem leftDerivedFunctorMinusComp_naturality_target
    {G' : D ⥤ E} [G'.Additive] (τ : G ⟶ G') :
    Functor.whiskerLeft F.leftDerivedFunctorMinus τ.leftDerivedFunctorMinus ≫
        F.leftDerivedFunctorMinusComp G' =
      F.leftDerivedFunctorMinusComp G ≫
        (Functor.whiskerLeft F τ).leftDerivedFunctorMinus := by
  refine Functor.leftDerived_ext (F ⋙ G').leftDerivedFunctorMinus
    (F ⋙ G').leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
    _ _ _ ?_
  apply NatTrans.ext
  funext K
  let X := (DerivedCategory.Minus.Q C).obj K
  let Y := F.mapCochainComplexMinus.obj K
  let L := G.leftDerivedFunctorMinus
  let L' := G'.leftDerivedFunctorMinus
  let t := τ.leftDerivedFunctorMinus.app (F.leftDerivedFunctorMinus.obj X)
  let u := τ.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q D).obj Y)
  let v := (DerivedCategory.LeftDerivedMinus.underivedMap
    (Functor.whiskerLeft F τ)).app K
  let δ := (Functor.whiskerLeft F τ).leftDerivedFunctorMinus.app X
  let cF := F.leftDerivedFunctorMinusCounit.app K
  let cG := G.leftDerivedFunctorMinusCounit.app Y
  let cG' := G'.leftDerivedFunctorMinusCounit.app Y
  let cFG := (F ⋙ G).leftDerivedFunctorMinusCounit.app K
  let cFG' := (F ⋙ G').leftDerivedFunctorMinusCounit.app K
  let k := (F.leftDerivedFunctorMinusComp G).app X
  let k' := (F.leftDerivedFunctorMinusComp G').app X
  have ht : t ≫ L'.map cF = L.map cF ≫ u :=
    (τ.leftDerivedFunctorMinus.naturality cF).symm
  have hu : u ≫ cG' = cG ≫ v :=
    Functor.leftDerivedNatTrans_app G.leftDerivedFunctorMinus G'.leftDerivedFunctorMinus
      G.leftDerivedFunctorMinusCounit G'.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso D)
      (DerivedCategory.LeftDerivedMinus.underivedMap τ) Y
  have hv : δ ≫ cFG' = cFG ≫ v :=
    Functor.leftDerivedNatTrans_app (F ⋙ G).leftDerivedFunctorMinus
      (F ⋙ G').leftDerivedFunctorMinus (F ⋙ G).leftDerivedFunctorMinusCounit
      (F ⋙ G').leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
      (DerivedCategory.LeftDerivedMinus.underivedMap (Functor.whiskerLeft F τ)) K
  have hk : k ≫ cFG = L.map cF ≫ cG := F.leftDerivedFunctorMinusComp_fac_app G K
  have hk' : k' ≫ cFG' = L'.map cF ≫ cG' := F.leftDerivedFunctorMinusComp_fac_app G' K
  change (t ≫ k') ≫ cFG' = (k ≫ δ) ≫ cFG'
  calc
    _ = t ≫ (k' ≫ cFG') := Category.assoc _ _ _
    _ = t ≫ (L'.map cF ≫ cG') := congrArg (fun f => t ≫ f) hk'
    _ = (t ≫ L'.map cF) ≫ cG' := (Category.assoc _ _ _).symm
    _ = (L.map cF ≫ u) ≫ cG' := congrArg (fun f => f ≫ cG') ht
    _ = L.map cF ≫ (u ≫ cG') := Category.assoc _ _ _
    _ = L.map cF ≫ (cG ≫ v) := congrArg (fun f => L.map cF ≫ f) hu
    _ = (L.map cF ≫ cG) ≫ v := (Category.assoc _ _ _).symm
    _ = (k ≫ cFG) ≫ v := congrArg (fun f => f ≫ v) hk.symm
    _ = k ≫ (cFG ≫ v) := Category.assoc _ _ _
    _ = k ≫ (δ ≫ cFG') := congrArg (fun f => k ≫ f) hv.symm
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory.Functor
