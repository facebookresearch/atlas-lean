/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.TwoStateUnfoldingVanHoff
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.TwoStateUnfoldingVanHoff`

With `R = 1`, `ΔH° = 300` and `ΔS° = 1` a unique midpoint exists; with `ΔS° = 0` and `ΔH° = 5`
the unfolded fraction is never `1 / 2`.
-/

namespace DomainsTest.Biology.Biochemistry.TwoStateUnfoldingVanHoff

open Domains.Biology.Biochemistry.TwoStateUnfoldingVanHoff

-- A unique midpoint exists, since `ΔS° ≠ 0` and `ΔH° / ΔS° = 300 > 0`.
example : ∃! Tm : ℝ, 0 < Tm ∧
    Real.exp (-(300 - Tm * 1) / (1 * Tm)) / (1 + Real.exp (-(300 - Tm * 1) / (1 * Tm))) = 1 / 2 :=
  ((twoStateUnfolding_vanHoff (R := 1) (ΔH := 300) (ΔS := 1) one_pos).2.1.2.1).mpr
    ⟨one_ne_zero, by norm_num⟩

-- With `ΔS° = 0` and `ΔH° ≠ 0` the protein is never half unfolded.
example (T : ℝ) (hT : 0 < T) :
    Real.exp (-(5 - T * 0) / (2 * T)) / (1 + Real.exp (-(5 - T * 0) / (2 * T))) ≠ 1 / 2 :=
  (twoStateUnfolding_vanHoff (R := 2) (ΔH := 5) (ΔS := 0) two_pos).2.1.2.2.2.2
    (Or.inl ⟨rfl, by norm_num⟩) T hT

#print axioms twoStateUnfolding_vanHoff

end DomainsTest.Biology.Biochemistry.TwoStateUnfoldingVanHoff
