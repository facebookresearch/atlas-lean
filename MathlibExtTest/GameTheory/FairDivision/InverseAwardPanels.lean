/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.InverseAwardPanels
import Mathlib.Tactic

open MathlibExt.GameTheory.InverseAwardPanels

example : ¬∃ u c, Generates (fun t i : Bool => if t=i then 2 else 0) u c := by
  rintro ⟨u, c, h⟩; have a := h true true; have b := h false false; have d := h true false
  simp only [ite_true, Bool.true_eq_false, ite_false] at a b d; grind
