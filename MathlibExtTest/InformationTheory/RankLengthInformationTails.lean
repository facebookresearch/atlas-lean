/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RankLengthInformationTails

open MeasureTheory InformationTheory

-- A nonintegral threshold still selects precisely the integer lengths below it.
example (p : PMF ℕ) (hp : Antitone p) :
    p.toMeasure.real {i | (2:ℝ) ^ (-(1/2:ℝ)) ≤ (p i).toReal} ≤
      p.toMeasure.real {i | (Nat.log 2 (i+1) : ℝ) ≤ 1/2} :=
  (rank_length_information_tails p hp (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) < 1)).1
