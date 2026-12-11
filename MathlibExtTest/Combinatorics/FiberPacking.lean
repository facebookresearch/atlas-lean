/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FiberPacking

/-! # Tests for packing whole fibers -/

-- One block of two elements cannot be sent intact to two singleton blocks.
example : ¬ ∃ e : Bool ≃ Bool, (id ∘ e).FactorsThrough (fun _ : Bool => ()) := by
  rintro ⟨e, h⟩
  have he : e false = e true := h (a := false) (b := true) rfl
  exact Bool.noConfusion (e.injective he)

-- Two singleton blocks can be sent to one block, and the packing criterion gives its capacities.
example : ∃ f : Bool → Unit, ∀ j, Fintype.card {x : Bool // f x = j} =
    Fintype.card {_ : Bool // () = j} := by
  apply (Function.exists_equiv_factorsThrough_iff_fiber_card id (fun _ : Bool => ())).mp
  exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
