/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Reflected random walks

This module starts with the reflection-at-zero recursion used in Lemma 2 of Durno et al.,
*Expanding the boundaries of local similarity analysis*, BMC Genomics 14 (Suppl 1), S3 (2013),
DOI: 10.1186/1471-2164-14-S1-S3.
-/

@[expose] public section

namespace ProbabilityTheory

/-- The endpoint of the walk reflected at zero, starting at zero and taking the increments in
list order. The update on increment `z` is `q ↦ max 0 (q + z)`. -/
def reflectedWalk {R : Type*} [Zero R] [Add R] [LinearOrder R] (increments : List R) : R :=
  increments.foldl (fun q z => max 0 (q + z)) 0

end ProbabilityTheory
