/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Prod

@[expose] public section

namespace MathlibExt.MeasureTheory

/-- **Rectangle in a Cartesian product.** For sets `X` and `Y`, the rectangle predicate
on subsets `R` of `X ×ˢ Y` holds exactly when `R = A ×ˢ B` for some sets `A ⊆ X`
and `B ⊆ Y`.

See Sheldon Axler, *Measure, Integration & Real Analysis*, §5A, Definition 5.1,
p. 117 (https://measure.axler.net/). -/
def_wanted IsRectangle {α β : Type*} (X : Set α) (Y : Set β) :
    {P : {R : Set (α × β) // R ⊆ X ×ˢ Y} → Prop // ∀ R,
      P R ↔ ∃ (A : Set α) (B : Set β),
        A ⊆ X ∧ B ⊆ Y ∧ (R : Set (α × β)) = A ×ˢ B}

end MathlibExt.MeasureTheory

end
