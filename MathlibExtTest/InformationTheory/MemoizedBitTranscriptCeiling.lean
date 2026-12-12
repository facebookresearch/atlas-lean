/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MemoizedBitTranscriptCeiling
import Mathlib.Tactic

open InformationTheory Finset

-- Permanent odds three and release odds two and five give worst odds 31/13.
example (b : Bool → Bool) :
    let u := fun i : Bool => if i then (2:ℝ) else 5
    let t := ∏ i,if b i then u i else 1/u i
    (3*t+1)/(t+3)=31/13 ↔ ∀ i,b i=true := by
  intro u t
  have h := ((memoized_bit_transcript_ceiling 3 (by norm_num) u
    (by intro i; cases i <;> norm_num [u])).2.2.2.1 b).2.1
  convert h using 1; norm_num [u,Fintype.prod_bool,t]
