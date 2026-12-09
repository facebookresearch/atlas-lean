/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Comparison through independently chosen identity normalizations

The canonical comparison keeps both normalization isomorphisms and cancels
only their common identity endpoint. This neutral producer is shared by the
triangle and identity-cap APIs.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedIdentityTriangles

variable {B : Type u} [Bicategory.{w, v} B] {x : B}

/-- The actual two normalization Isos give the full comparison through their SAME identity endpoint. -/
def comparison {f g : x ⟶ x} (i : f ≅ 𝟙 x) (j : g ≅ 𝟙 x) : f ≅ g := i ≪≫ j.symm

end CategoryTheory.Bicategory.NormalizedIdentityTriangles

end

end
