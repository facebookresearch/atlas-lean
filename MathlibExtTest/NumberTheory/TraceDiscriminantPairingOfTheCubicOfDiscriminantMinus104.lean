/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceDiscriminantPairingOfTheCubicOfDiscriminantMinus104

import Mathlib.Tactic

open MetaMathlibExt Module

variable {K : Type*} [Field K] [Algebra ℚ K] (a : K) (h : a ^ 3 = a + 2)
  (b : Basis (Fin 3) ℚ K) (hb : ∀ i, b i = ![1, a, a ^ 2] i)

example (x : Fin 3 → ℚ) :
    IsIntegral ℤ (b.equivFun.symm x) ↔ ∀ i, ∃ z : ℤ, x i = z :=
  (cubic_minus104_trace_discriminant_pairing a h b hb).1 x

example :
    let t := (a + a ^ 2) / 2
    ∃ S : AddSubgroup K, t ∈ S ∧ t * t ∉ S := by
  obtain ⟨S, _, ht, _, hs, _⟩ := cubic_minus104_unique_trace_overlattice a h b hb
  exact ⟨S, ht, hs⟩
