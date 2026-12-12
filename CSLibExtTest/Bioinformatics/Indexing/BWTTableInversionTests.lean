/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.BWTTableInversion
meta import CSLibExt.Bioinformatics.Indexing.BWTTableInversion

/-! # Tests for table-driven Burrows–Wheeler inversion -/

namespace Cslib.Bioinformatics.Indexing.BWT

-- The sentinel is at row 4, not the starting row. Both 1 and 3 repeat in the column.
private def column : List (WithBot ℕ) :=
  [↑(1 : ℕ), ↑(3 : ℕ), ↑(3 : ℕ), ↑(2 : ℕ), ⊥, ↑(1 : ℕ), ↑(1 : ℕ)]

#guard bwt ([2, 1, 3, 1, 3, 1] : List ℕ) = column
#guard lastColumnRanks column = #[0, 0, 1, 0, 0, 1, 2]
#guard lfTable column = #[1, 5, 6, 4, 0, 2, 3]
#guard invertTable column = ([2, 1, 3, 1, 3, 1] : List ℕ).map (↑)

#guard invertTable (bwt ([] : List ℕ)) = []
#guard lfTable (bwt ([] : List ℕ)) = #[0]
#guard invertTable (bwt ([7] : List ℕ)) = [↑(7 : ℕ)]
#guard lfTable (bwt ([7] : List ℕ)) = #[1, 0]

end Cslib.Bioinformatics.Indexing.BWT
