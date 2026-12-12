/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ReverseArrivalExactness
import Mathlib.Tactic

open MathlibExt.GameTheory.ReverseArrivalExactness

example : credit (fun S : Finset Bool => if S.card=2 then 8 else 0) true ∅=4 := by
  classical
  norm_num [credit, Finset.card_compl]
