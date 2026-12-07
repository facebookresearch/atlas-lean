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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Full product swap involution

This neutral product module owns the existing full swap theorem. Its original
public name and independent universe parameters are retained for source clients.
-/

@[expose] public section

namespace CategoryTheory.Gurski.AlgebraicTrihomFrames

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- Swapping twice is the identity as a complete pseudofunctor. -/
theorem swap_comp_swap_full :
    (Bicategory.Prod.swap A B).toPseudofunctor.comp
        (Bicategory.Prod.swap B A).toPseudofunctor = Pseudofunctor.id (A × B) := by
  refine Pseudofunctor.ext' rfl (fun x => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · change 𝟙 (𝟙 x.1) ≫ 𝟙 (𝟙 x.1) = 𝟙 (𝟙 x.1)
      exact Category.comp_id _
    · change 𝟙 (𝟙 x.2) ≫ 𝟙 (𝟙 x.2) = 𝟙 (𝟙 x.2)
      exact Category.comp_id _
  · apply Prod.ext
    · change 𝟙 (f.1 ≫ g.1) ≫ 𝟙 (f.1 ≫ g.1) = 𝟙 (f.1 ≫ g.1)
      exact Category.comp_id _
    · change 𝟙 (f.2 ≫ g.2) ≫ 𝟙 (f.2 ≫ g.2) = 𝟙 (f.2 ≫ g.2)
      exact Category.comp_id _

end CategoryTheory.Gurski.AlgebraicTrihomFrames
