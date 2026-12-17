/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeCoefficientRows
public import MathlibExt.Algebra.Homology.Functor
import Mathlib.Tactic

/-!
# Target-functor transport of the same native second page

Apply a homology-preserving target functor to the actual native second-page
reader of one coefficient bicomplex functor. The canonical homology comparison
then reads its value in homology of the target functor's original-row complex.
Actual coefficient arrows and target natural transformations preserve this
reader, including noninvertible maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v uD vD uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J]
  (M : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]
  (hneg : ∀ j i r, r < 0 → IsZero (((M.obj j).X i).X r))
  (T : C ⥤ D) [T.PreservesZeroMorphisms] [T.PreservesHomology]

local notation "S" => productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg
local notation "R" q => productTotalOriginalColumnHomologyCoefficientFunctor M q
local notation "e" j p q => productTotalNativeSecondPageOriginalRowHomologyIso
  (M.obj (Opposite.unop j)) (hneg (Opposite.unop j)) p q

/-- The target functor reads the same actual second page through the original mapped row. -/
def productTotalNativeSecondPageTargetRowHomologyIso (j : Jᵒᵖ) (p q : ℤ) :
    T.obj (((S.obj j).page 2).X (p, q)) ≅
      ((T.mapHomologicalComplex (.up ℤ)).obj ((R q).obj j)).homology p :=
  T.mapIso (e j p q) ≪≫
    ((mapHomologyFunctorIso (c := .up ℤ) p T).app ((R q).obj j)).symm

/-- Actual coefficient arrows preserve the target-functor second-page reader. -/
@[reassoc]
theorem productTotalNativeSecondPageTargetRowHomologyIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p q : ℤ) :
    T.map (((S.map f).hom 2 (by omega)).f (p, q)) ≫
        (productTotalNativeSecondPageTargetRowHomologyIso M hneg T k p q).hom =
      (productTotalNativeSecondPageTargetRowHomologyIso M hneg T j p q).hom ≫
        homologyMap ((T.mapHomologicalComplex (.up ℤ)).map ((R q).map f)) p := by
  have hm := productTotalNativeSecondPageOriginalRowHomologyIso_coefficient M hneg f p q
  have ht := congrArg T.map hm
  simp only [Functor.map_comp] at ht
  have hn := (mapHomologyFunctorIso (c := .up ℤ) p T).inv.naturality ((R q).map f)
  change T.map (homologyMap ((R q).map f) p) ≫
      ((mapHomologyFunctorIso (c := .up ℤ) p T).app ((R q).obj k)).inv =
    ((mapHomologyFunctorIso (c := .up ℤ) p T).app ((R q).obj j)).inv ≫
      homologyMap ((T.mapHomologicalComplex (.up ℤ)).map ((R q).map f)) p at hn
  simp only [productTotalNativeSecondPageTargetRowHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, ht, Category.assoc, hn]

/-- Target natural transformations preserve the original-row reader of the same native page. -/
@[reassoc]
theorem productTotalNativeSecondPageTargetRowHomologyIso_target
    (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]
    (τ : T ⟶ U) (j : Jᵒᵖ) (p q : ℤ) :
    τ.app (((S.obj j).page 2).X (p, q)) ≫
        (productTotalNativeSecondPageTargetRowHomologyIso M hneg U j p q).hom =
      (productTotalNativeSecondPageTargetRowHomologyIso M hneg T j p q).hom ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((R q).obj j)) p := by
  let hT := (mapHomologyFunctorIso (c := .up ℤ) p T).app ((R q).obj j)
  let hU := (mapHomologyFunctorIso (c := .up ℤ) p U).app ((R q).obj j)
  have h := mapHomologyFunctorIso_naturality_transformation ((R q).obj j) p T U τ
  change homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((R q).obj j)) p ≫
      hU.hom = hT.hom ≫ τ.app (((R q).obj j).homology p) at h
  have hn : τ.app (((R q).obj j).homology p) ≫ hU.inv =
      hT.inv ≫ homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((R q).obj j)) p := by
    rw [← cancel_mono hU.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h]
    simp only [Iso.inv_hom_id_assoc]
  have hc := τ.naturality (e j p q).hom
  simp only [productTotalNativeSecondPageTargetRowHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  change τ.app (((S.obj j).page 2).X (p, q)) ≫ U.map (e j p q).hom ≫ hU.inv =
    T.map (e j p q).hom ≫ hT.inv ≫
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((R q).obj j)) p
  rw [← Category.assoc, ← hc, Category.assoc, hn]

/-- The target-functor original-row comparison is natural in all coefficient objects. -/
def productTotalNativeSecondPageTargetRowHomologyNatIso (p q : ℤ) :
    S ⋙ SpectralSequence.pageFunctor C
        (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 2 (by omega) ⋙
        eval C (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)) (p, q) ⋙ T ≅
      R q ⋙ T.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) p :=
  NatIso.ofComponents
    (fun j => productTotalNativeSecondPageTargetRowHomologyIso M hneg T j p q)
    (by
      intro j k f
      exact productTotalNativeSecondPageTargetRowHomologyIso_coefficient M hneg T f p q)

end HomologicalComplex₂
