/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricRiceOrder
import Mathlib.Tactic

open InformationTheory

-- For tail ratio 3/4 the divisor two gives a mean of 23/7 bits and minimizes
-- over every Rice divisor, not just its neighbors.
example : let q : ℝ := 3/4
    let E := fun k : ℕ => (k:ℝ)+1+∑' j : ℕ,q^((2^k)*(j+1))
    E 1 = 23/7 ∧ ∀ j, 23/7 ≤ E j := by
  intro q E
  have h := geometric_rice_order q (by norm_num [q]) (by norm_num [q])
  have prev (j : ℕ) (eq : j+1=1) : 1 ≤ q^(2^j)+(q^(2^j))^2 := by
    have zero : j=0 := by omega
    subst j; norm_num [q]
  have opt := (h.2.2 1).mpr ⟨by norm_num [q],prev⟩
  have a : E 1 = 23/7 := by convert h.1 1 using 1; norm_num [q]
  exact ⟨a,fun j => a ▸ opt j⟩
