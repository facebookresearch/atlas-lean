/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.Fiber
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.SSetAnodyneLifting
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.PathSpace
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexFilteredColimits
import MathlibExt.AlgebraicTopology.SimplicialSet.SubcomplexQuotient
import MathlibExt.AlgebraicTopology.SimplicialSet.CompStructCompat
import MathlibExt.AlgebraicTopology.SimplicialSet.MonoidalCompat
import MathlibExt.AlgebraicTopology.SimplicialSet.ProdStdSimplexOneCompat

/-!
# Clients of the original simplicial fiber, path and quotient maps

Fiber labels, endpoint evaluations and braiding, filtered cocones and
quotient descent retain their original maps and universe parameters.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Simplicial

universe u

noncomputable section

example {X Y : SSet.{u}} (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (SSet.Subcomplex.fiber f y).ι ≫ f = SSet.const y :=
  SSet.Subcomplex.fiber_ι_comp f y

example {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (g : X ⟶ X') (h : Y ⟶ Y') (hc : g ≫ f' = f ≫ h)
    {y : Y _⦋0⦌} {y' : Y' _⦋0⦌} (hy : h.app _ y = y') :
    SSet.Subcomplex.mapFiber g h hc hy ≫ (SSet.Subcomplex.fiber f' y').ι =
      (SSet.Subcomplex.fiber f y).ι ≫ g :=
  SSet.Subcomplex.mapFiber_ι g h hc hy

example (X : SSet.{u}) : SSet.constPath X ≫ SSet.eval₀ = 𝟙 X :=
  SSet.eval₀_constPath X

example (X : SSet.{u}) : SSet.constPath X ≫ SSet.eval₁ = 𝟙 X :=
  SSet.eval₁_constPath X

example {A B : SSet.{u}} (f : A ⟶ SSet.pathSpace B) :
    f ≫ (SSet.eval₀ : SSet.pathSpace B ⟶ B) =
      SSet.ι₀ ≫ (β_ A (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry f :=
  SSet.comp_eval₀_eq_ι₀_braiding_uncurry f

example {A B : SSet.{u}} (f : A ⟶ SSet.pathSpace B) :
    f ≫ (SSet.eval₁ : SSet.pathSpace B ⟶ B) =
      SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry f :=
  SSet.comp_eval₁_eq_ι₁_braiding_uncurry f

example {J : Type u} [Category.{u} J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} (hF : ∀ j, SSet.KanComplex (F.obj j))
    {c : Cocone F} (hc : IsColimit c) : SSet.KanComplex c.pt :=
  SSet.KanComplex.ofIsFilteredColimit hF hc

example {X : SSet.{u}} (A : X.Subcomplex) :
    A.ι ≫ A.toQuotient = SSet.const A.quotient₀ :=
  SSet.Subcomplex.ι_quotient A

example {X T : SSet.{u}} (A : X.Subcomplex) (f : X ⟶ T) (t₀ : T _⦋0⦌)
    (hf : A.ι ≫ f = SSet.const t₀) : A.toQuotient ≫ A.descQuotient f t₀ hf = f :=
  SSet.Subcomplex.toQuotient_descQuotient A f t₀ hf

example {X T : SSet.{u}} (A : X.Subcomplex) (f : X ⟶ T) (t₀ : T _⦋0⦌)
    (hf : A.ι ≫ f = SSet.const t₀) : (A.descQuotient f t₀ hf).app _ A.quotient₀ = t₀ :=
  SSet.Subcomplex.descQuotient_app_quotient₀ A f t₀ hf
