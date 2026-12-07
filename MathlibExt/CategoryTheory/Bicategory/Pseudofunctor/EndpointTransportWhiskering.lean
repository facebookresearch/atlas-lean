/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic

/-!
# SAME whole strong-transformation endpoint transport commutes with actual whiskering

Complete original pseudofunctor endpoint equalities are retained before
postwhiskering or prewhiskering. The entire strong transformation,
including its components and both naturality maps, is unchanged by the
order of these two actual operations.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The SAME complete endpoint transport is retained under actual postwhiskering by the whole
native pseudofunctor. -/
theorem transportEndpoints_pfWhiskerRight {F F' G G' : A ⥤ᵖ B}
    (hF : F = F') (hG : G = G') (η : F' ⟶ G') (Q : B ⥤ᵖ C) :
    pfWhiskerRight (transportEndpoints hF hG η) Q =
      transportEndpoints (congrArg (fun K => K.comp Q) hF) (congrArg (fun K => K.comp Q) hG)
        (pfWhiskerRight η Q) := by
  cases hF
  cases hG
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
