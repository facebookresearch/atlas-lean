/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedCubePebbling

open MetaMathlibExt.WeightedCubePebbling

namespace MathlibExtTest.Combinatorics.Additive.WeightedCubePebbling

-- On the directed cube with weights `2` and `3`, any six pebbles move one pebble to the top
-- vertex when every move is allowed (the predicate `True` is admissible: a combined pebble
-- may carry the empty payload).
example (C : Cfg (Vertex [2, 3]) ℕ) (h : 6 ≤ size C) :
    Solv (fun _ _ => True) (top [2, 3]) 1 C :=
  solv_top_of_prod_le_size (ws := [2, 3]) (Good := fun _ _ => True) (by decide) (by decide)
    (by
      simp only [Adm]
      refine ⟨?_, ⟨?_, trivial, trivial⟩, ⟨?_, trivial, trivial⟩⟩ <;>
        exact fun _ _ _ _ => ⟨0, trivial, Multiset.zero_le _⟩)
    (fun _ _ _ => trivial) h

end MathlibExtTest.Combinatorics.Additive.WeightedCubePebbling
