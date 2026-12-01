/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierReindexing

/-!
# Composition of object reindexings

For functions `a : O → D` and `b : A → O`, reindexing a simplicial category `D` twice gives the same
labelled enrichment as reindexing along `a ∘ b`. The two enriched projection functors compose to the
projection for this composite function.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.CarrierReindexing
open FixedObjects

variable {A O : Type u} (D : Carrier.{u}) (a : O → D) (b : A → O)

/--
For `a : O → D` and `b : A → O`, the twice-reindexed labelled simplicial category equals the target
reindexed along `a ∘ b`.
-/
theorem nested_object :
    object (object D a).val (fun s => vertex (object D a) (b s)) =
      object D (fun s => a (b s)) := rfl

/--
For `a : O → D` and `b : A → O`, the two reindexing projections compose to `toTarget D (fun s => a
(b s))`.
-/
theorem nested_projection :
    toTarget (object D a).val (fun s => vertex (object D a) (b s)) ≫ toTarget D a =
      toTarget D (fun s => a (b s)) := by
  apply EnrichedFunctor.ext SSet.{u} (fun _ => rfl)
  intro x y
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom rfl = 𝟙 _
  simp only [eqToHom_refl, Category.id_comp]

end CategoryTheory.SimplicialEnrichment.CarrierReindexing
