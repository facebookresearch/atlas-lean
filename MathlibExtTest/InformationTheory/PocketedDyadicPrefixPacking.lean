/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PocketedDyadicPrefixPacking

namespace InformationTheory

open PocketCode

-- Three words at depth zero and one root. Four pockets open at depth one, so the last
-- six-cell bill fits exactly; the shortfall nevertheless costs two immediate roots.
example : IsLeast {h : ℕ | feasible (1 + h) [(3,4),(0,0)]} 2 := by
  have h := (pocketed_dyadic_prefix_packing 1 1 [(3,4),(0,0)] rfl (by decide)
    ⟨0,by decide,by decide⟩).2
  exact h

end InformationTheory
