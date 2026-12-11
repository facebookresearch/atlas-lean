/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegerPolynomialIntegralCertificate

open Polynomial

#print axioms even_power_integral_certificate

example (P : ℤ[X]) (h : P ≠ 0) : 0 < ∫ x : ℝ in 0..1, (aeval x P)^2 := by
  have hb := (even_power_integral_certificate P h 1 (by decide)).2
  have hL : 0 < ((Finset.range (2*1*P.natDegree+1)).lcm (fun i ↦ i+1) : ℕ) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (by simp))
  exact (div_pos zero_lt_one (by exact_mod_cast hL)).trans_le hb
