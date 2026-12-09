/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BlockExchangeKmers

/-! # Tests for exchanging blocks with equal borders

The two exchange theorems are tested on concrete words whose lists of `L`-mers are permutations
of each other without being equal. Words whose repeated factor is shorter than `L - 1` show that
the hypothesis on the factor cannot be dropped. -/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.BlockExchangeKmers

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

/-! ### `kmers_exchange_interleaved` -/

-- `[0] ++ [1,1] ++ [3] ++ [2,2] ++ [4] ++ [1,1] ++ [5] ++ [2,2] ++ [6]` has the interleaved
-- repeated factors `[1,1]` and `[2,2]`; exchanging the gaps `[3]` and `[5]` keeps every `3`-mer.
example : (kmers 3 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6]).Perm
    (kmers 3 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6]) :=
  kmers_exchange_interleaved (L := 3) (A := [1, 1]) (B := [2, 2]) (by decide) (by decide)
    (by decide) [0] [3] [4] [5] [6]

-- The exchange is not the identity on the list of `3`-mers: the two lists differ as lists, so
-- the permutation above has content.
example : kmers 3 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6] ≠
    kmers 3 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6] := by decide

-- The `4`-mers already reach across the factor `[1,1]`, and the exchanged word then has
-- different `4`-mers: the hypothesis `L - 1 ≤ |A|` cannot be dropped.
example : ¬ (kmers 4 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6]).Perm
    (kmers 4 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6]) := by decide

-- Gaps and flanks may be empty and may be shorter than `L - 1`.
example : (kmers 3 [1, 1, 2, 2, 1, 1, 5, 2, 2]).Perm (kmers 3 [1, 1, 5, 2, 2, 1, 1, 2, 2]) :=
  kmers_exchange_interleaved (L := 3) (A := [1, 1]) (B := [2, 2]) (by decide) (by decide)
    (by decide) [] [] [] [5] []

/-! ### `kmers_exchange_triple` -/

-- `[0] ++ [1,1] ++ [2] ++ [1,1] ++ [3] ++ [1,1] ++ [4]` has three copies of `[1,1]`; exchanging
-- the gaps `[2]` and `[3]` keeps every `3`-mer.
example : (kmers 3 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4]).Perm
    (kmers 3 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4]) :=
  kmers_exchange_triple (L := 3) (A := [1, 1]) (by decide) (by decide) [0] [2] [3] [4]

example : kmers 3 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4] ≠ kmers 3 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4] := by
  decide

-- The `4`-mers reach across the factor `[1,1]`, and the exchanged word then has different
-- `4`-mers.
example : ¬ (kmers 4 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4]).Perm
    (kmers 4 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4]) := by decide

end Cslib.Bioinformatics.Assembly.BlockExchangeKmers

end
