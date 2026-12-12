/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TranscriptHellingerRectangle

open InformationTheory

-- One speaker sends the input bit; the second responds to the previous public bit pair.
example := transcript_hellinger_rectangle 2
  (fun i _ x => if x = i then (1 : ℝ) else 0)
  (fun j h x => if x = (j ^^ (h.head?.getD (false, false)).1) then (1 : ℝ) else 0)
  (by intros; split <;> norm_num) (by intros; split <;> norm_num)
  (by intros; simp) (by intros; simp)
