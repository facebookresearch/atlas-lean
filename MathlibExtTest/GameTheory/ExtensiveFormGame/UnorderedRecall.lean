/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.UnorderedRecall

open MathlibExt.GameTheory.ExtensiveFormGame MathlibExt.GameTheory

-- If all personal decision prefixes are empty, the set criterion certifies recall.
example {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [DecidableEq ι]
    (t : ExtensiveFormGame ι I A) (i : ι)
    (empty : ∀ (l : t.Leaf) (p q : List (OwnMove A i)) (h : I i) (a : A i h),
      t.trace i l = p ++ ⟨h, a⟩ :: q → p = []) : t.PerfectRecall i := by
  apply perfectRecall_of_same_past_sets
  intro l l' p q p' q' h a b e e' x
  rw [empty l p q h a e, empty l' p' q' h b e']
