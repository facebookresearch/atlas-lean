/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareLatticeIAndOnePlusIMaps

open MetaMathlibExt Complex

example : let Λ := PeriodPair.square.lattice
    let π := Λ.mkQ
    ∃ g : (ℂ ⧸ Λ) →+ (ℂ ⧸ Λ), ∃ w ≠ 0, g w = 0 ∧ ∀ z : ℂ, g (π z) = π ((1 + I) * z) := by
  obtain ⟨_,g,_,formula,_,ne,ker⟩ := square_lattice_i_and_one_plus_i_maps
  exact ⟨g,_,ne,(ker _).mpr (Or.inr rfl),formula⟩

-- The forward direction: every kernel element is one of the two listed classes.
example : let Λ := PeriodPair.square.lattice
    let π := Λ.mkQ
    ∃ g : (ℂ ⧸ Λ) →+ (ℂ ⧸ Λ), (∀ z : ℂ, g (π z) = π ((1 + I) * z)) ∧
      ∀ u, g u = 0 → u = 0 ∨ u = π ((1 + I) / 2) := by
  obtain ⟨_,g,_,formula,_,_,ker⟩ := square_lattice_i_and_one_plus_i_maps
  exact ⟨g,formula,fun u hu => (ker u).mp hu⟩
