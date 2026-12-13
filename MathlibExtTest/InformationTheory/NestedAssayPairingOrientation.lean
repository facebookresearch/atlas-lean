/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NestedAssayPairingOrientation
import Mathlib.Tactic

open InformationTheory

-- Both (.1,.8) and (.2,.9) fit. Every follow-up symmetric about .5 remains uninformative.
example (i j : ℝ) : (i-1/5)*(9/10-j)=(i-1/10)*(4/5-j) ↔ i+j=1 := by
  have h := (nested_assay_pairing_orientation (3/10) (2/5) (3/5) (7/10)
    (by norm_num) (by norm_num) (1/10) (4/5)).2 i j (by norm_num)
  norm_num at h; apply h.trans; constructor <;> intro e <;> linarith only [e]
