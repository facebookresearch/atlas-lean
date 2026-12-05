/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# Tests for torsors under a sheaf of modules
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsor

open _root_.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {M : Sheaf J (ModuleCat.{w} R)}

/-- The action of a torsor is bijective at each section. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) : Function.Bijective (T.act U p) :=
  T.bijective U p

/-- Torsors are locally nonempty. -/
example (T : SheafTorsor M) (X : C) : Presheaf.nonemptySieve T.P.obj X ∈ J X :=
  T.locallyNonempty X

/-- The trivial torsor acts by addition. -/
example [J.HasSheafCompose (forget (ModuleCat.{w} R))] (U : Cᵒᵖ) (p m : M.obj.obj U) :
    (SheafTorsor.trivial M).act U (show (SheafTorsor.trivial M).P.obj.obj U from p) m = p + m :=
  SheafTorsor.trivial_act U p m

/-- The twist by `s` acts through `s`. -/
example (T : SheafTorsor M) (s : M ≅ M) (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (T.twist s).act U p m = T.act U p ((s.hom.hom.app U).hom m) :=
  SheafTorsor.twist_act T s U p m

/-- Twisting by the identity changes nothing. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (T.twist (Iso.refl M)).act U p m = T.act U p m :=
  rfl

/-- Morphisms of torsors commute with the actions. -/
example {T T' : SheafTorsor M} (f : T ⟶ T') (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    f.hom.hom.app U (T.act U p m) = T'.act U (f.hom.hom.app U p) m :=
  SheafTorsor.hom_act f U p m

end MathlibExtTest.CategoryTheory.Sites.SheafTorsor
