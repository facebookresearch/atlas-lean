/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianResidueFibres

open MetaMathlibExt

example : ∃ z : GaussianInt ⧸ Ideal.span {(2:GaussianInt)}, z ≠ 0 ∧ z^2 = 0 := by
  obtain ⟨_,_,hn,hs⟩ := gaussian_fibre_two_dual_numbers
  exact ⟨_,hn,hs⟩
