/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HenselSquareRootExamples

open MetaMathlibExt

example : letI : Fact (Nat.Prime 2) := ⟨by decide⟩; ∃! x : ℤ_[2], x^2=17 ∧ ‖x-1‖ < 1/2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨r,hr,hd,_,_,hu⟩ := two_adic_roots_seventeen
  exact ⟨r,⟨hr,hd⟩,fun y hy ↦ hu y hy.1 hy.2⟩
