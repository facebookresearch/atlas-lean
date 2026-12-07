/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Tricategory.Basic
import MathlibExtTest.CategoryTheory.Tricategory.Fixtures

/-!
# Tricategory basic tests

Interface elaboration checks using the terminal fixture.
-/
namespace CategoryTheory.Tricategory.BasicTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans
open TricategoryStruct TricategoryData TricategoryCells
open CategoryTheory.Tricategory.Fixtures
open scoped Pseudofunctor.StrongTrans

example : Quiver T0 := inferInstance
example : CategoryStruct T0 := inferInstance
example : TricategoryStruct T0 := inferInstance

example (a : T0) : (CategoryStruct.id a : a ⟶ a) = T1.mk := rfl
example {a b c : T0} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g : a ⟶ c) = T1.mk := rfl

example (a b : T0) : (a ⟶ b) = T1 := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : f ◁ₜ η = TricategoryStruct.whiskerLeft₂ f η := rfl
example {B : Type} [TricategoryStruct B] {a b c : B} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : η ▷ₜ h = TricategoryStruct.whiskerRight₂ η h := rfl
example {B : Type} [TricategoryStruct B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') : η ⊗ₜ θ = TricategoryStruct.tensor₂ η θ := rfl

-- compL / compR object lemmas are definitional (protect normalizer contract).
example (a b c d : T0) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compL a b c d).obj (f, g, h) = (f ≫ g) ≫ h := rfl

example (a b c d : T0) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compR a b c d).obj (f, g, h) = f ≫ (g ≫ h) := rfl

example (B : Type) [TricategoryStruct B] (a b c d : B) :
    TricategoryStruct.Hom₃ B a b c d = ((a ⟶ b) × (b ⟶ c) × (c ⟶ d)) := rfl
example (B : Type) [TricategoryStruct B] (a b c d e : B) :
    TricategoryStruct.Hom₄ B a b c d e = ((a ⟶ b) × (b ⟶ c) × (c ⟶ d) × (d ⟶ e)) := rfl

-- compL / compR map component lemmas expose explicit nested comp' (normalizer-facing).
example {B : Type} [TricategoryStruct B] {a b c d : B}
    {X Y : Hom₃ B a b c d} (f : X ⟶ Y) :
    (compL a b c d).map f =
      (show (compL a b c d).obj X ⟶ (compL a b c d).obj Y from
        comp'.map
          (Prod.mkHom
            (comp'.map
              (Prod.mkHom f.1 f.2.1 :
                (X.1, X.2.1) ⟶ (Y.1, Y.2.1)))
            f.2.2)) := rfl

example {B : Type} [TricategoryStruct B] {a b c d : B}
    {X Y : Hom₃ B a b c d} (f : X ⟶ Y) :
    (compR a b c d).map f =
      (show (compR a b c d).obj X ⟶ (compR a b c d).obj Y from
        comp'.map
          (Prod.mkHom f.1
            (comp'.map (Prod.mkHom f.2.1 f.2.2 : X.2 ⟶ Y.2)))) := rfl

example {B : Type} [TricategoryStruct B] {a b c d : B}
    {X Y : Hom₃ B a b c d} {f g : X ⟶ Y} (η : f ⟶ g) :
    (compL a b c d).map₂ η =
      (show (compL a b c d).map f ⟶ (compL a b c d).map g from
        comp'.map₂
          (Prod.mkHom
            (comp'.map₂
              (Prod.mkHom η.1 η.2.1 :
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1)) ⟶
                  ((g.1, g.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))))
            η.2.2)) := rfl

example {B : Type} [TricategoryStruct B] {a b c d : B}
    {X Y : Hom₃ B a b c d} {f g : X ⟶ Y} (η : f ⟶ g) :
    (compR a b c d).map₂ η =
      (show (compR a b c d).map f ⟶ (compR a b c d).map g from
        comp'.map₂
          (Prod.mkHom η.1
            (comp'.map₂ (Prod.mkHom η.2.1 η.2.2 : f.2 ⟶ g.2)))) := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (preComp f c).obj g = f ≫ g := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : (preComp f c).map η = f ◁ₜ η := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    {η θ : g ⟶ h} (Γ : η ⟶ θ) : (preComp f c).map₂ Γ = comp'.map₂ (𝟙 (𝟙 f), Γ) := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) (h : b ⟶ c) :
    (postComp a h).obj f = f ≫ h := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) : (postComp a h).map η = η ▷ₜ h := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) (h : b ⟶ c) : (postComp a h).map₂ Γ = comp'.map₂ (Γ, 𝟙 (𝟙 h)) := rfl

example (a b : T0) : preComp (𝟙 a) b = unitL a b := rfl

example (a b : T0) : postComp a (𝟙 b) = unitR a b := rfl

example {B : Type} [TricategoryData B] {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ₜ f g h = TricategoryData.assoc₂ f g h := rfl
example {B : Type} [TricategoryData B] {a b : B} (f : a ⟶ b) :
    λ_ₜ f = TricategoryData.lUnit₂ f := rfl
example {B : Type} [TricategoryData B] {a b : B} (f : a ⟶ b) :
    ρ_ₜ f = TricategoryData.rUnit₂ f := rfl

example {B : Type} [TricategoryData B] {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') (h : c ⟶ d) :
    TricategoryData.assocNatM f η h =
      (associator (a:=a) (b:=b) (c:=c) (d:=d)).hom.naturality
        (a:=(f,g,h)) (b:=(f,g',h)) (𝟙 f, η, 𝟙 h) := rfl

-- K5 six-object endpoints are pinned to corrected T(a₁,a₆), not T(a₁,a₅). Discriminating.
example {B : Type} [Tricategory B] {a b c d e z : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (((f ≫ g) ≫ h) ≫ i) ≫ j ⟶ f ≫ (g ≫ (h ≫ (i ≫ j))) :=
  k5Src f g h i j

example {B : Type} [Tricategory B] {a b c d e z : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (((f ≫ g) ≫ h) ≫ i) ≫ j ⟶ f ≫ (g ≫ (h ≫ (i ≫ j))) :=
  k5Tgt f g h i j

example {B : Type} [Tricategory B] {a b c d e z : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    k5Src f g h i j ⟶ k5Tgt f g h i j :=
  k5Left f g h i j

example {B : Type} [Tricategory B] {a b c d e z : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    k5Src f g h i j ⟶ k5Tgt f g h i j :=
  k5Right f g h i j

example {B : Type} [TricategoryCells B] {a b c d e : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i = (α_ₜ f g h ▷ₜ i) ≫ α_ₜ f (g ≫ h) i ≫ (f ◁ₜ α_ₜ g h i) := rfl

example : Tricategory T0 := inferInstance

-- preComp / postComp 2-cell actions use dedicated notation; object, 1-cell,
-- and identity equalities are pinned above.
example {B : Type} [TricategoryStruct B] {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    {η θ : g ⟶ h} (Γ : η ⟶ θ) : (preComp f c).map₂ Γ = f ◁◁ₜ Γ := rfl

example {B : Type} [TricategoryStruct B] {a b c : B} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) (h : b ⟶ c) : (postComp a h).map₂ Γ = Γ ▷▷ₜ h := rfl

end CategoryTheory.Tricategory.BasicTests
