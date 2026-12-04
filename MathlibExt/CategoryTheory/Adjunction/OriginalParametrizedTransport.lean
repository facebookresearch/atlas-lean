/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Actual transport of full parametrized adjunctions

The original adjunction families and their complete parameter naturality
construct scalar precomposition and right-functor comparison. These
helpers retain the full original bifunctors and all their maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uP vP uV vV uS vS uD vD

open CategoryTheory Opposite

namespace CategoryTheory.ParametrizedAdjunction.OriginalTransport

variable {P : Type uP} [Category.{vP} P]
  {V : Type uV} [Category.{vV} V]
  {S : Type uS} [Category.{vS} S]
  {D : Type uD} [Category.{vD} D]

/-- Restrict every original parameter, with the same whole parameter-natural adjunction. -/
def parameterPrecomp {F : V ⥤ P ⥤ D} {G : Vᵒᵖ ⥤ D ⥤ P}
    (adj : F ⊣₂ G) (H : S ⥤ V) : H ⋙ F ⊣₂ H.op ⋙ G :=
  ParametrizedAdjunction.mk' (fun K => adj.adj (H.obj K)) (by
    intro K L k X Y f
    exact adj.homEquiv_naturality_one (H.map k) f)

/-- Precompose the actual scalar tensor by the original scalar left adjoint. -/
@[reducible]
def scalarPrecompTensor (F : P ⥤ V ⥤ D) (H : S ⥤ V) : P ⥤ S ⥤ D :=
  F ⋙ (Functor.whiskeringLeft S V D).obj H

/-- Postcompose the actual complete Hom bifunctor by the original scalar right adjoint. -/
@[reducible]
def scalarPostcompHom (G : Pᵒᵖ ⥤ D ⥤ V) (R : V ⥤ S) : Pᵒᵖ ⥤ D ⥤ S :=
  G ⋙ (Functor.whiskeringRight D V S).obj R

/-- The full original scalar adjunction composes with every original tensor/Hom adjunction. -/
def scalarAdjunction {F : P ⥤ V ⥤ D} {G : Pᵒᵖ ⥤ D ⥤ V}
    (adj : F ⊣₂ G) {H : S ⥤ V} {R : V ⥤ S} (a : H ⊣ R) :
    scalarPrecompTensor F H ⊣₂ scalarPostcompHom G R :=
  ParametrizedAdjunction.mk' (fun X => a.comp (adj.adj X)) (by
    intro X Y f K Z g
    rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    change a.homEquiv K _ (adj.homEquiv ((F.map f).app (H.obj K) ≫ g)) =
      a.homEquiv K _ (adj.homEquiv g) ≫ R.map ((G.map f.op).app Z)
    rw [adj.homEquiv_naturality_one, a.homEquiv_naturality_right])

/-- Compare right bifunctors while retaining the entire original left bifunctor and its maps. -/
def rightIso {F : P ⥤ V ⥤ D} {G G' : Pᵒᵖ ⥤ D ⥤ V}
    (adj : F ⊣₂ G) (e : G ≅ G') : F ⊣₂ G' :=
  ParametrizedAdjunction.mk' (fun X => (adj.adj X).ofNatIsoRight (e.app (op X))) (by
    intro X Y f K Z g
    rw [Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_ofNatIsoRight_apply]
    change adj.homEquiv ((F.map f).app K ≫ g) ≫ (e.hom.app (op X)).app Z =
      (adj.homEquiv g ≫ (e.hom.app (op Y)).app Z) ≫ (G'.map f.op).app Z
    rw [adj.homEquiv_naturality_one]
    have he := congrArg (fun t => t.app Z) (e.hom.naturality f.op)
    simp only [NatTrans.comp_app] at he
    calc
      _ = adj.homEquiv g ≫
          ((G.map f.op).app Z ≫ (e.hom.app (op X)).app Z) := Category.assoc _ _ _
      _ = adj.homEquiv g ≫
          ((e.hom.app (op Y)).app Z ≫ (G'.map f.op).app Z) :=
        congrArg (fun h => adj.homEquiv g ≫ h) he
      _ = _ := (Category.assoc _ _ _).symm)

end CategoryTheory.ParametrizedAdjunction.OriginalTransport
