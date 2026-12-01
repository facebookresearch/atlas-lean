/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.SymmetricLaxTransportQuillen
public import MathlibExt.CategoryTheory.Monoidal.Mon.LaxTransportAdjunction

/-!
# Existing modules over the actual transported monoid

Specialize ordinary lax module transport to the actual unit of the monoid
adjunction constructed from the tensor-word free provider and reflexive
monoid colimits. This construction accepts neither a transported monoid
adjunction nor a strong-monoidal left functor as an input.

The weak-equivalence theorem for the underlying left comparison is a
separate cell-induction result. The ordinary construction below does not
replace its cofibrant-unit or model hypotheses.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open scoped CategoryTheory.Obj

namespace CategoryTheory.SymmetricLaxModuleTransport

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D]
  [MonoidalClosed C] [MonoidalClosed D]
  [HasColimits C] [HasColimits D]
  (G : D ⥤ C) [G.LaxBraided] {F : C ⥤ D} (adj : F ⊣ G)

/-- Transport and restrict along the actual weak monoid-transport unit. -/
def rightFunctorFromTransportUnit (A : Mon C) :
    Mod D ((Mon.laxTransportLeftFunctor G adj).obj A).X ⥤ Mod C A.X :=
  rightFunctor G (Mon.laxTransportUnit G adj A)

/-- The scalar map is the actual constructed monoid-transport unit. -/
theorem rightFunctorFromTransportUnit_action (A : Mon C)
    (N : Mod D ((Mon.laxTransportLeftFunctor G adj).obj A).X) :
    ((rightFunctorFromTransportUnit G adj A).obj N).mod.smul =
      ((Mon.laxTransportUnit G adj A).hom ▷ G.obj N.X) ≫
        Functor.LaxMonoidal.μ G ((Mon.laxTransportLeftFunctor G adj).obj A).X N.X ≫
          G.map N.mod.smul := rfl

/-- The constructed module left functor over the actual transported monoid. -/
def moduleLeftFunctorFromTransportUnit (A : Mon C) :
    Mod C A.X ⥤ Mod D ((Mon.laxTransportLeftFunctor G adj).obj A).X :=
  moduleLeftFunctor G (Mon.laxTransportUnit G adj A) adj

/-- The actual transported-monoid module adjunction. -/
def moduleAdjunctionFromTransportUnit (A : Mon C) :
    moduleLeftFunctorFromTransportUnit G adj A ⊣
      rightFunctorFromTransportUnit G adj A :=
  moduleAdjunction G (Mon.laxTransportUnit G adj A) adj

/-- The underlying comparison for this actual module adjunction. -/
def moduleUnderlyingComparisonFromTransportUnit (A : Mon C) :
    Mod.forget (D := C) A.X ⋙ F ⟶
      moduleLeftFunctorFromTransportUnit G adj A ⋙
        Mod.forget (D := D) ((Mon.laxTransportLeftFunctor G adj).obj A).X :=
  moduleUnderlyingComparison G (Mon.laxTransportUnit G adj A) adj

end CategoryTheory.SymmetricLaxModuleTransport

end
