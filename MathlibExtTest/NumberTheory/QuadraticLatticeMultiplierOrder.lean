/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticLatticeMultiplierOrder

open MetaMathlibExt Submodule

example {K : Type*} [Field K] [Algebra ℚ K] (e : Module.Basis (Fin 2) ℚ K)
    (he : e 0 = 1) (t : K) (ht : e 1 = t) (h : (2 : K) * t ^ 2 + t + 1 = 0)
    (x : K) : (∀ y ∈ span ℤ ({1, t} : Set K), x * y ∈ span ℤ ({1, t} : Set K)) ↔
      x ∈ Algebra.adjoin ℤ {(2 : K) * t} := by
  have H := quadratic_lattice_multiplier_order_leading_coefficient e he t ht 2 1 1
    (by decide) (by decide) (by simpa using h) x
  simpa only [Int.cast_ofNat] using H.1.trans H.2
