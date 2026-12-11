/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareLatticeIAndOnePlusIMaps

open MetaMathlibExt Complex

example : let Λ := GaussianInt.toComplex.toAddMonoidHom.range
    let π := QuotientAddGroup.mk' Λ
    ∃ g : (ℂ ⧸ Λ) →+ (ℂ ⧸ Λ), ∃ w ≠ 0, g w = 0 ∧ ∀ z : ℂ, g (π z) = π ((1 + I) * z) := by
  obtain ⟨_,g,_,formula,_,ne,ker⟩ := square_lattice_i_and_one_plus_i_maps
  exact ⟨g,_,ne,(ker _).mpr (Or.inr rfl),formula⟩
