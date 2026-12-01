/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryFactorReduction
import MathlibExt.Combinatorics.PaperfoldingReducedComplexity

open InfiniteWord MathlibExt.Combinatorics.ReducedComplexitiesWanted

-- Compute four length-nine reductions from the letters and `List.destutter`, without
-- using the complexity theorem or the general analysis of even and odd starts.
example :
    [3, 0, 2, 11].map (fun i => redWord (factorList paperfoldingSeq 9 i)) =
      [[false, true, false, true], [false, true, false, true, false],
        [true, false, true, false, true], [true, false, true, false, true, false]] := by
  have h0 : paperfoldingSeq 0 = false := paperfoldingSeq_even 0
  have h1 : paperfoldingSeq 1 = false := (paperfoldingSeq_odd 0).trans h0
  have h2 : paperfoldingSeq 2 = true := paperfoldingSeq_even 1
  have h3 : paperfoldingSeq 3 = false := (paperfoldingSeq_odd 1).trans h1
  have h4 : paperfoldingSeq 4 = false := paperfoldingSeq_even 2
  have h5 : paperfoldingSeq 5 = true := (paperfoldingSeq_odd 2).trans h2
  have h6 : paperfoldingSeq 6 = true := paperfoldingSeq_even 3
  have h7 : paperfoldingSeq 7 = false := (paperfoldingSeq_odd 3).trans h3
  have h8 : paperfoldingSeq 8 = false := paperfoldingSeq_even 4
  have h9 : paperfoldingSeq 9 = false := (paperfoldingSeq_odd 4).trans h4
  have h10 : paperfoldingSeq 10 = true := paperfoldingSeq_even 5
  have h11 : paperfoldingSeq 11 = true := (paperfoldingSeq_odd 5).trans h5
  have h12 : paperfoldingSeq 12 = false := paperfoldingSeq_even 6
  have h13 : paperfoldingSeq 13 = true := (paperfoldingSeq_odd 6).trans h6
  have h14 : paperfoldingSeq 14 = true := paperfoldingSeq_even 7
  have h15 : paperfoldingSeq 15 = false := (paperfoldingSeq_odd 7).trans h7
  have h16 : paperfoldingSeq 16 = false := paperfoldingSeq_even 8
  have h17 : paperfoldingSeq 17 = false := (paperfoldingSeq_odd 8).trans h8
  have h18 : paperfoldingSeq 18 = true := paperfoldingSeq_even 9
  have h19 : paperfoldingSeq 19 = false := (paperfoldingSeq_odd 9).trans h9
  simp only [List.map_cons, List.map_nil, redWord_factorList_eq_destutter]
  rw [show List.range' 3 9 = [3, 4, 5, 6, 7, 8, 9, 10, 11] by decide,
    show List.range' 0 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,
    show List.range' 2 9 = [2, 3, 4, 5, 6, 7, 8, 9, 10] by decide,
    show List.range' 11 9 = [11, 12, 13, 14, 15, 16, 17, 18, 19] by decide]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19]
  decide

example : rhoRed paperfoldingSeq 9 = 4 :=
  rhoRed_paperfolding_eight_mul_add_one 1 (by decide)
