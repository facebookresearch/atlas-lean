/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentClosedEquivalence

/-!
# The whole canonical closed equivalence comparison as a bifunctor isomorphism

The existing actual equivalence comparison is invertible. Its proved
source and target naturality assemble the SAME canonical mate into a
whole internal-Hom bifunctor isomorphism. Carrier and Hom universes of
the two closed Cartesian categories remain independent.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]

/-- The SAME canonical closed mate is an actual whole bifunctor isomorphism for every Cartesian equivalence. -/
def equivalenceBifunctorIso (e : C ≌ D) :
    (MonoidalClosed.internalHom (C := C)) ⋙ (Functor.whiskeringRight C C D).obj e.functor ≅
      e.functor.op ⋙ (MonoidalClosed.internalHom (C := D)) ⋙
        (Functor.whiskeringLeft C D D).obj e.functor := by
  refine NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun X => equivalenceComparisonIso e A.unop X)
    (by
      intro X Y f
      exact comparison_target e.functor A.unop f)) ?_
  intro A B a
  ext X
  exact (comparison_source e.functor a.unop X).symm

/-- Every complete bifunctor component is the SAME original canonical comparison mate. -/
theorem equivalenceBifunctorIso_hom_app (e : C ≌ D) (A X : C) :
    ((equivalenceBifunctorIso e).hom.app (Opposite.op A)).app X = (comparison e.functor A).app X := rfl

end CategoryTheory.MonoidalClosedComparison
