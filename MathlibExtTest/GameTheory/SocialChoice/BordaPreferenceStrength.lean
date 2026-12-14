/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.BordaPreferenceStrength

open MathlibExt.GameTheory.SocialChoice ArrowWanted

-- Exact tie preservation is part of independence, not just preservation of strict wins.
example {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] {P Q : Profile A I} {x y : A}
    (h : ∀ i, (rankAbove (P i) y : ℤ) - rankAbove (P i) x =
      (rankAbove (Q i) y : ℤ) - rankAbove (Q i) x) (ht : bordaScore P x = bordaScore P y) :
    bordaScore Q x = bordaScore Q y := (borda_comparison_of_rank_gaps_eq P Q x y h).2.mp ht
