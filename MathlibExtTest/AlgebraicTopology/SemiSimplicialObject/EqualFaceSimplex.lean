/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.EqualFaceSimplex
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Tactic

/-! The face quotient, its signed gluing and two different relative endpoint classes. -/

open CategoryTheory CategoryTheory.Limits Opposite EqualFaceSimplex
open scoped Simplicial
noncomputable section
namespace EqualFaceSimplexTest

-- The two endpoints of an ordered edge were genuinely different before taking the quotient.
example : ∃ a b : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ, a ≠ b ∧
    (projection 1).app (op ⦋0⦌ₛ) a = (projection 1).app (op ⦋0⦌ₛ) b := by
  refine ⟨SemiSimplexCategory.δ 0, SemiSimplexCategory.δ 1, ?_, ?_⟩
  · intro eq
    have := congrArg (fun f : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ ↦ SemiSimplexCategory.homEquiv f 0) eq
    exact (by decide : (1 : Fin 2) ≠ 0) this
  · exact Subsingleton.elim (α := PLift (0 < 2)) _ _

private abbrev Z := AddCommGrpCat.of ℤ

-- Compared to the equal-face edge, the equal-face tetrahedron has two surviving relative
-- cells: its triangle is now the bottom cell and its tetrahedron is the odd top cell.
example : Nonempty ((relative Z (by decide : 2 ≤ 4)).homology 2 ≅ Z) ∧
    Nonempty ((relative Z (by decide : 2 ≤ 4)).homology 3 ≅ Z) ∧
    IsZero ((relative Z (by decide : 2 ≤ 4)).homology 1) := by
  refine ⟨⟨relativeCoordinate Z _ ?_⟩, ⟨relativeCoordinate Z _ ?_⟩, relative_vanish Z _ _ ?_⟩
  all_goals norm_num [Survives]

-- The next triangle fills the edge with coefficient +1; the tetrahedron attaches with
-- zero connecting map, and the 4-simplex kills its top class. Coefficients may be torsion.
example (R : AddCommGrpCat.{0}) :
    (relativeCoordinate R (by decide : 2 ≤ 3) (oneCell 2)).inv ≫
        (shortExact R (by decide : 2 ≤ 3)).δ 2 1 rfl =
      (absoluteCoordinate R 1 1 (Or.inr ⟨rfl, by decide⟩)).inv ∧
    (shortExact R (by decide : 3 ≤ 4)).δ 3 2 rfl = 0 ∧
    HomologicalComplex.homologyMap (chainIncl R (by decide : 4 ≤ 5)) 3 = 0 :=
  ⟨connecting_even R 1 (by decide), connecting_odd R 2 (by decide),
    inclusion_positive R (m := 3) (n := 4) (by decide) 3 (by decide)⟩

-- The quotient of a point still has exactly one vertex; a stage taken relative to
-- itself has zero homology even if that stage has a nonzero odd top class.
example : Nonempty ((chains Z 1).homology 0 ≅ Z) ∧
    ∀ k, IsZero ((relative Z (le_refl 4)).homology k) :=
  ⟨⟨absoluteCoordinate Z 0 0 (Or.inl rfl)⟩, fun k ↦ relative_vanish Z _ k (by
    rintro ⟨l, t, _⟩; omega)⟩

end EqualFaceSimplexTest
