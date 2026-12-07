/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFLeSucc

/-!
# Tests for pointwise order of generalized Hofstadter functions

These tests check strict inequality and equality at positive inputs using the tabulated
values of `F_2` and `F_3`, and use the pointwise theorem at positive parameter values.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 1.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFLeSucc

open MetaMathlibExt

example : hofstadterF 2 7 < hofstadterF 3 7 := by
  have h₂ : ((List.range 11).map (hofstadterF 2))[7]? = some 4 :=
    congrArg (fun l : List ℕ => l[7]?) hofstadterF_small_values.1
  have h₃ : ((List.range 11).map (hofstadterF 3))[7]? = some 5 :=
    congrArg (fun l : List ℕ => l[7]?) hofstadterF_small_values.2
  simp only [List.getElem?_map, List.getElem?_range (by decide : 7 < 11),
    Option.map_some, Option.some.injEq] at h₂ h₃
  rw [h₂, h₃]
  decide

example : hofstadterF 2 6 = hofstadterF 3 6 := by
  have h₂ : ((List.range 11).map (hofstadterF 2))[6]? = some 4 :=
    congrArg (fun l : List ℕ => l[6]?) hofstadterF_small_values.1
  have h₃ : ((List.range 11).map (hofstadterF 3))[6]? = some 4 :=
    congrArg (fun l : List ℕ => l[6]?) hofstadterF_small_values.2
  simp only [List.getElem?_map, List.getElem?_range (by decide : 6 < 11),
    Option.map_some, Option.some.injEq] at h₂ h₃
  exact h₂.trans h₃.symm

example : hofstadterF 1 8 ≤ hofstadterF 2 8 :=
  hofstadterF_le_succ (by decide : 1 ≤ 1) 8

example : hofstadterF 2 7 ≤ hofstadterF 4 7 :=
  (hofstadterF_le_succ (by decide : 1 ≤ 2) 7).trans
    (hofstadterF_le_succ (by decide : 1 ≤ 3) 7)

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFLeSucc
