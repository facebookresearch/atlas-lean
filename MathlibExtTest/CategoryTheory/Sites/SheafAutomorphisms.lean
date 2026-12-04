/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafAutomorphisms
public import MathlibExt.CategoryTheory.Monoidal.Closed.GroupObjects
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
Consumer tests for automorphism sheaves and groups of generalized internal-Hom
elements. The sheaf section uses an arbitrary site and value universe, with an
explicitly supplied closed sheaf category and no subcanonicity.
-/

open CategoryTheory Limits MonoidalCategory MonObj
open scoped MonObj

universe w v u

namespace SheafAutomorphismsTest

section Sheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

local instance : MonoidalCategory (Sheaf J (Type w)) :=
  (inferInstance : CartesianMonoidalCategory (Sheaf J (Type w))).toMonoidalCategory

example (M : Mon (Sheaf J (Type w))) :
    Mono (Sheaf.unitsInclusion J M) := inferInstance

example (M : Mon (Sheaf J (Type w))) :
    μ[(Sheaf.unitsGroup J M).X] ≫ Sheaf.unitsInclusion J M =
      (Sheaf.unitsInclusion J M ⊗ₘ Sheaf.unitsInclusion J M) ≫ μ[M.X] :=
  Sheaf.unitsInclusion_mul J M

example (M : Mon (Sheaf J (Type w))) :
    η[(Sheaf.unitsGroup J M).X] ≫ Sheaf.unitsInclusion J M = η[M.X] :=
  Sheaf.unitsInclusion_one J M

example (X : Sheaf J (Type w)) [Closed X] :
    η[(Sheaf.automorphismGroup J X).X] ≫ Sheaf.automorphismInclusion J X =
      MonoidalClosed.id X :=
  Sheaf.automorphismInclusion_one J X

example (X : Sheaf J (Type w)) [Closed X] :
    μ[(Sheaf.automorphismGroup J X).X] ≫ Sheaf.automorphismInclusion J X =
      (Sheaf.automorphismInclusion J X ⊗ₘ Sheaf.automorphismInclusion J X) ≫
        MonoidalClosed.comp X X X :=
  Sheaf.automorphismInclusion_mul J X

example (X W : Sheaf J (Type w)) [Closed X]
    (f g : W ⟶ (Sheaf.automorphismGroup J X).X)
    (h : f ≫ Sheaf.automorphismInclusion J X = g ≫ Sheaf.automorphismInclusion J X) :
    f = g :=
  (cancel_mono _).1 h

/-- The value universe is independent of the site universes: a small site with
sheaves valued in a larger universe, closed by Mathlib's sheaf instance. -/
example {D : Type} [SmallCategory D] (K : GrothendieckTopology D)
    [HasSheafify K (Type 1)] (X : Sheaf K (Type 1)) :
    letI := Sheaf.closedOfFullMonoidal K X
    Mono (Sheaf.automorphismInclusion K X) := by
  let := Sheaf.closedOfFullMonoidal K X
  infer_instance

end Sheaves

section Points

/-- The units of the monoid sheaf of the trivial site show the sections are
genuine units: the unit section is invertible with itself as inverse. -/
example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (M : Mon (Sheaf J (Type w))) (U : Cᵒᵖ) :
    ((Sheaf.unitsPresheaf J M).obj U : Type w) = ((Sheaf.monoidPoints J M).obj U)ˣ := rfl

end Points

section GenElements

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

example (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    MonoidalClosed.curryHomMulEquiv A G (f * g) =
      MonoidalClosed.curryHomMulEquiv A G f * MonoidalClosed.curryHomMulEquiv A G g :=
  map_mul _ f g

example (A : C) [Closed A] (G : Grp C) (f : A ⟶ G.X) :
    (MonoidalClosed.curryHomMulEquiv A G).symm (MonoidalClosed.curryHomMulEquiv A G f) = f :=
  MulEquiv.symm_apply_apply _ _

example (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    MonoidalClosed.curryHomMulEquiv A G (g⁻¹ * f) =
      (MonoidalClosed.curryHomMulEquiv A G g)⁻¹ * MonoidalClosed.curryHomMulEquiv A G f :=
  MonoidalClosed.curry'_inv_mul A G f g

/-- In `Type`, the group of `Bool`-elements of the symmetric group on three
letters is noncommutative, so currying cannot be checked by commutativity alone. -/
example : (fun _ : Bool ↦ (Equiv.swap (0 : Fin 3) 1)) * (fun _ ↦ Equiv.swap 1 2) ≠
    (fun _ : Bool ↦ (Equiv.swap (1 : Fin 3) 2)) * (fun _ ↦ Equiv.swap 0 1) := by
  intro h
  have := congrFun h true
  revert this
  decide

end GenElements

end SheafAutomorphismsTest
