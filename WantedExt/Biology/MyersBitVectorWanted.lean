/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Alignment.MyersBitVector

@[expose] public section

namespace WantedExt.Biology.MyersBitVectorWanted

open Cslib.Bioinformatics.Alignment.MyersBitVector

/-- For a nonempty pattern `P`, any text `T` and any integer threshold `k`, Myers' bit-vector
algorithm reports, in increasing order, exactly the positions `1 ≤ j ≤ T.length` satisfying
`(dp P T P.length j : ℤ) ≤ k`. Empty texts and negative thresholds are allowed.

Source: G. Myers, "A fast bit-vector algorithm for approximate string matching based on dynamic
programming", J. ACM 46(3) (1999), 395–415, Sections 2–3 (Lemma 1 and the column-update
algorithm), https://doi.org/10.1145/316542.316550.

Source: J. Kärkkäinen, *String Processing Algorithms*, University of Helsinki, Autumn 2016,
lecture 7, Algorithm 3.21, with lecture 6, Theorem 3.8,
https://www.cs.helsinki.fi/u/tpkarkka/teach/16-17/SPA/lecture07.pdf,
https://www.cs.helsinki.fi/u/tpkarkka/teach/16-17/SPA/lecture06.pdf. -/
public theorem_wanted myersMatches_eq {α : Type*} [DecidableEq α] {P : List α}
    (hP : P ≠ []) (T : List α) (k : ℤ) :
    myersMatches P T k =
      (List.range' 1 T.length).filter fun j ↦ (dp P T P.length j : ℤ) ≤ k

end WantedExt.Biology.MyersBitVectorWanted
