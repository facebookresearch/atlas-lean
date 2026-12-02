/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPAuxiliaryRelation

namespace MathlibExt.NumberTheory.LeonardoPWanted

-- Zero is a multiple of every admissible p.
example (p : ℕ) (hp : 2 ≤ p) : seqAZ p 0 = seqBZ p 1 - 1 := by
  simpa using seqAZ_eq_seqBZ p 0 hp

-- The correction is present at a later multiple, including the exceptional p=2 forcing period.
example : seqAZ 2 4 = seqBZ 2 5 - 1 := by
  simpa using seqAZ_eq_seqBZ 2 4 (by decide)

-- It vanishes between multiples.
example : seqAZ 3 4 = seqBZ 3 5 := by
  simpa using seqAZ_eq_seqBZ 3 4 (by decide)

#print axioms seqAZ_eq_seqBZ

end MathlibExt.NumberTheory.LeonardoPWanted
