/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SUnitOrdersContainClassNumberLattice

open MetaMathlibExt NumberField IsDedekindDomain WithZero
open scoped NumberField

example (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, ∀ v : S,
      v.val.valuation K ((u : Kˣ) : K) = exp (classNumber K : ℤ) := by
  obtain ⟨u,H⟩ := s_unit_orders_contain_class_number_lattice K S (fun _ ↦ -1)
  exact ⟨u,fun v ↦ by simpa using H v⟩
