/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Terminal
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.TensorUnit.TerminalFunctor
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.TensorUnit.Universal

/-!
# The terminal strict two-category as a two-sided unit for cubical functors

The importing examples use the singleton instances of the terminal strict two-category,
uniqueness of strict functors out of it, and the left and right unit correspondences between
cubical functors and strict maps. The corepresentability witnesses used here are those of the
terminal unit in either variable; no Gray tensor of two arbitrary strict two-categories is
assumed or asserted.
-/

namespace CategoryTheory.GrayMonoidal.TerminalUnitTests

open CategoryTheory Opposite CategoryTheory.Gray CategoryTheory.GrayMonoidal.TensorUnit

universe x w v xC wC vC

section Singleton

/-- Any two objects of the terminal source are equal. -/
example (a b : GrayMonoidal.Gray.Terminal.{v}) : a = b := Subsingleton.elim a b

/-- Any two one-cells of the terminal source are equal as values of the one-cell type. -/
example (f g : GrayMonoidal.Gray.TerminalHom.{w}) : f = g := Subsingleton.elim f g

/-- The prescribed object map of a strict functor out of the terminal source is constant. -/
example {D : Type vC} (obj : GrayMonoidal.Gray.Terminal.{v} → D) (a b) : obj a = obj b :=
  congrArg obj (Subsingleton.elim a b)

end Singleton

section TerminalFunctor

variable {D : Type vC} [Bicategory.{xC, wC} D]

/-- Two strict functors from the terminal source with one object map are equal. -/
example {obj : GrayMonoidal.Gray.Terminal.{v} → D}
    (F G : letI := (GrayMonoidal.Gray.unit.{x, w, v}).bicategory
      StrictFunctor GrayMonoidal.Gray.Terminal.{v} D obj) : F = G :=
  StrictFunctor.terminal_ext F G

/-- In particular every such strict functor into a strict target is the constant strict functor
at its unique value. -/
example [Bicategory.Strict D] (d : D) (F : letI := (GrayMonoidal.Gray.unit.{x, w, v}).bicategory
      StrictFunctor GrayMonoidal.Gray.Terminal.{v} D (fun _ => d)) :
    F = (letI := (GrayMonoidal.Gray.unit.{x, w, v}).bicategory; StrictFunctor.const d) :=
  StrictFunctor.terminal_ext _ _

end TerminalFunctor

section Universal

variable {A : GrayMonoidal.Gray.{x, w, v}} {C : GrayMonoidal.Gray.{xC, wC, vC}}

/-- The cubical functor built from a strict map is that map in the nonterminal variable. -/
example (G : GrayMonoidal.Gray.Hom A C) (a : A) : (cubicalLeft G).obj point a = G.obj a := rfl

example (G : GrayMonoidal.Gray.Hom A C) (a : A) : (cubicalRight G).obj a point = G.obj a := rfl

/-- Restricting the left-unit cubical functor of a strict map recovers the map. -/
example (G : GrayMonoidal.Gray.Hom A C) : leftEquiv A C (cubicalLeft G) = G :=
  (leftEquiv A C).apply_symm_apply G

example (G : GrayMonoidal.Gray.Hom A C) : rightEquiv A C (cubicalRight G) = G :=
  (rightEquiv A C).apply_symm_apply G

/-- Every cubical functor on the left unit is rebuilt from its restriction. -/
example (F : Cub GrayMonoidal.Gray.unit.{x, w, v} A C) : cubicalLeft (leftEquiv A C F) = F :=
  leftEquiv_reconstruct F

example (F : Cub A GrayMonoidal.Gray.unit.{x, w, v} C) : cubicalRight (rightEquiv A C F) = F :=
  rightEquiv_reconstruct F

/-- The restriction keeps the object map in the nonterminal variable. -/
example (F : Cub A GrayMonoidal.Gray.unit.{x, w, v} C) (a : A) :
    (rightEquiv A C F).obj a = F.obj a point := rfl

/-- Cubical functors on the left unit with equal restrictions are equal. -/
example (F G : Cub GrayMonoidal.Gray.unit.{x, w, v} A C)
    (h : leftEquiv A C F = leftEquiv A C G) : F = G :=
  (leftEquiv A C).injective h

/-- Swapping the left-unit cubical functor of a strict map gives its right-unit cubical
functor. -/
example (G : GrayMonoidal.Gray.Hom A C) : (cubicalLeft G).swap = cubicalRight G :=
  right_ext _ _ rfl HEq.rfl

end Universal

section Corepresentability

variable {A C D : GrayMonoidal.Gray.{x, w, v}}

/-- The left-unit correspondence is natural: postcomposition corresponds to composition. -/
example (K : C ⟶ D) (F : Cub GrayMonoidal.Gray.unit A C) :
    leftEquiv A D (F.postcomp K) = leftEquiv A C F ≫ K := by
  with_unfolding_all rfl

/-- The corepresenting bijection of the left unit sends a strict map to its cubical functor. -/
example (G : A ⟶ C) : (isTensorUnitLeft A).homEquiv G = cubicalLeft G := rfl

example (G : A ⟶ C) : (isTensorUnitRight A).homEquiv G = cubicalRight G := rfl

/-- Any object corepresenting cubical functors on the left unit is isomorphic to the other
variable. -/
noncomputable example (A T : GrayMonoidal.Gray.{x, w, v})
    (h : IsTensorOf GrayMonoidal.Gray.unit A T) : T ≅ A :=
  h.uniqueUpToIso (isTensorUnitLeft A)

noncomputable example (A T : GrayMonoidal.Gray.{x, w, v})
    (h : IsTensorOf A GrayMonoidal.Gray.unit T) : T ≅ A :=
  h.uniqueUpToIso (isTensorUnitRight A)

end Corepresentability

#print axioms CategoryTheory.Gray.StrictFunctor.terminal_ext
#print axioms CategoryTheory.GrayMonoidal.TensorUnit.leftEquiv
#print axioms CategoryTheory.GrayMonoidal.TensorUnit.rightEquiv
#print axioms CategoryTheory.GrayMonoidal.TensorUnit.isTensorUnitLeft
#print axioms CategoryTheory.GrayMonoidal.TensorUnit.isTensorUnitRight

end CategoryTheory.GrayMonoidal.TerminalUnitTests
