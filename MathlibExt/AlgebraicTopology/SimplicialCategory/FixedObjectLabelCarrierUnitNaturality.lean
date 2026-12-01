/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelCarrierUnit

/-!
# Naturality of the enriched label-pushforward unit

For any function `a : A → O` and fixed-label enriched functor `F : C ⟶ D`, the enriched units into
label pushforward form a commuting square with `F` and its pushed-forward functor.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O) {C D : FixedObjects A}

/--
For `F : C ⟶ D`, the enriched units satisfy `carrierUnit a C ≫ (map a F).val = F.val ≫ carrierUnit a
D`.
-/
theorem carrierUnit_naturality (F : C ⟶ D) :
    carrierUnit a C ≫ (map a F).val = F.val ≫ carrierUnit a D := by
  have h := congrArg (fun G : C ⟶ LabelRestriction.object a (object a D) =>
    G.val ≫ CarrierReindexing.toTarget (object a D).val (fun s => vertex (object a D) (a s)))
      (unit_naturality a F)
  exact (carrierUnit_projection a C (map a F)).symm.trans (h.trans (Category.assoc _ _ _))

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
