/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexWTwoOfThree
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.FundamentalGroupoidPiOne

/-!
# Clients of basepoint transport and Kan weak-equivalence cancellation

The action retains arbitrary degrees, original vertices and explicit basepoint
equalities. Cancellation and the component criterion use the actual source maps.
-/

open CategoryTheory
open scoped Simplicial

universe u

noncomputable section

example {X : SSet.{u}} [SSet.KanComplex X] (n : ℕ) (x : X _⦋0⦌) :
    SSet.KanComplex.π.action (n := n) (𝟙 (SSet.FundamentalGroupoid.mk (X := X) x)) =
      (_root_.id : SSet.KanComplex.π n X x → SSet.KanComplex.π n X x) :=
  SSet.KanComplex.π.action_id x

example {X : SSet.{u}} [SSet.KanComplex X] {n : ℕ} {x y z : X _⦋0⦌}
    (p : SSet.FundamentalGroupoid.mk (X := X) x ⟶ SSet.FundamentalGroupoid.mk y)
    (q : SSet.FundamentalGroupoid.mk (X := X) y ⟶ SSet.FundamentalGroupoid.mk z) :
    SSet.KanComplex.π.action (n := n) (p ≫ q) =
      SSet.KanComplex.π.action (n := n) q ∘ SSet.KanComplex.π.action (n := n) p :=
  SSet.KanComplex.π.action_comp p q

example {X : SSet.{u}} [SSet.KanComplex X] {n : ℕ} {x y : X _⦋0⦌}
    (p : SSet.FundamentalGroupoid.mk (X := X) x ⟶ SSet.FundamentalGroupoid.mk y)
    (a : SSet.KanComplex.π n X x) :
    (SSet.KanComplex.π.actionEquiv (n := n) p).symm
      (SSet.KanComplex.π.actionEquiv (n := n) p a) = a :=
  (SSet.KanComplex.π.actionEquiv p).symm_apply_apply a

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {n : ℕ} {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (f : X ⟶ Y)
    (p : SSet.FundamentalGroupoid.mk (X := X) x ⟶ SSet.FundamentalGroupoid.mk y)
    (hx : f.app _ x = x') (hy : f.app _ y = y') (a : SSet.KanComplex.π n X x) :
    HEq (SSet.KanComplex.π.map f hy n (SSet.KanComplex.π.action p a))
      (SSet.KanComplex.π.action ((SSet.mapFundamentalGroupoid f).map p)
        (cast (congrArg (SSet.KanComplex.π n Y) hx.symm)
          (SSet.KanComplex.π.map f hx n a))) :=
  SSet.KanComplex.π.action_naturality_eq f p hx hy a

example {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SSet.KanComplex.W f) (hfg : SSet.KanComplex.W (f ≫ g)) :
    SSet.KanComplex.W g :=
  SSet.KanComplex.W.of_precomp hf hfg

example {A B C D : SSet.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D}
    (hab : SSet.KanComplex.W (a ≫ b)) (hbc : SSet.KanComplex.W (b ≫ c)) :
    SSet.KanComplex.W a :=
  SSet.KanComplex.W.left_of_comp_comp hab hbc

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y) :
    SSet.KanComplex.W f ↔ Function.Bijective (SSet.mapπ₀ f) ∧
      ∀ (n : ℕ) (x : X _⦋0⦌),
        Function.Bijective (SSet.KanComplex.π.map (x := x) f rfl (n + 1)) :=
  SSet.KanComplex.W_iff f

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y) :
    (SSet.mapFundamentalGroupoid f).IsEquivalence ↔
      Function.Bijective (SSet.mapπ₀ f) ∧
        ∀ x : X _⦋0⦌, Function.Bijective (SSet.KanComplex.π.map (x := x) f rfl 1) :=
  SSet.KanComplex.isEquivalence_mapFundamentalGroupoid_iff f

example {A B C D : SSet.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D}
    (hab : SSet.realizationWeakEquivalences (a ≫ b))
    (hbc : SSet.realizationWeakEquivalences (b ≫ c)) : SSet.realizationWeakEquivalences a :=
  SSet.realizationWeakEquivalences.left_of_comp_comp hab hbc
