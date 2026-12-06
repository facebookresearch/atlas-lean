/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Components of an actual whole equality modification

The equality Iso of two complete strong transformations has its
identity component after transport. Both directions and all original
modification naturalities are inherited from the whole equality Iso.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G : A ⥤ᵖ B}

/-- A whole equality Iso has the original identity forward component. -/
theorem eqToIso_hom_app_heq {η θ : F ⟶ G} (h : η = θ) (a : A) :
    HEq ((eqToIso h).hom.as.app a) (𝟙 (η.app a)) := by
  cases h
  rfl

/-- Its entire inverse has the same identity component after the equality transport. -/
theorem eqToIso_inv_app_heq {η θ : F ⟶ G} (h : η = θ) (a : A) :
    HEq ((eqToIso h).inv.as.app a) (𝟙 (η.app a)) := by
  cases h
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
