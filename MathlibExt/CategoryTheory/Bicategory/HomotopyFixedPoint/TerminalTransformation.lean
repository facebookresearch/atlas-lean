/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalEvaluation

/-!
# Lifting the exact point one-cell to an original terminal transformation

The singleton-source component construction retains the supplied one-cell
and proves the naturality laws. Its identity square retains both original
component pseudofunctor mapId values.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wB vB uB

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- Lift the same original point one-cell by the singleton-source component construction. -/
noncomputable def pointTransformation
    (P Q : Functors.{wT, vT, uT, wB, vB, uB} B)
    (f : P.obj sourcePoint.{uT} ⟶ Q.obj sourcePoint.{uT}) : P ⟶ Q :=
  Pseudofunctor.SingletonSource.componentTransformation sourcePoint.{uT} P Q f

/-- The lift evaluates to the supplied original one-cell literally. -/
@[simp] theorem pointTransformation_app
    (P Q : Functors.{wT, vT, uT, wB, vB, uB} B)
    (f : P.obj sourcePoint.{uT} ⟶ Q.obj sourcePoint.{uT}) :
    (pointTransformation P Q f).app sourcePoint.{uT} = f := rfl

/-- Its entire identity square retains both actual original mapId isomorphisms. -/
theorem pointTransformation_naturality
    (P Q : Functors.{wT, vT, uT, wB, vB, uB} B)
    (f : P.obj sourcePoint.{uT} ⟶ Q.obj sourcePoint.{uT}) :
    (pointTransformation P Q f).naturality sourceIdentity =
      whiskerRightIso (P.mapId sourcePoint.{uT}) f ≪≫ λ_ f ≪≫
        (ρ_ f).symm ≪≫ whiskerLeftIso f (Q.mapId sourcePoint.{uT}).symm := by
  with_unfolding_all
    exact Pseudofunctor.StrongTrans.naturality_id_iso
      (pointTransformation P Q f) sourcePoint.{uT}

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent
