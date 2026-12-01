/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import Mathlib.Analysis.Normed.Ring.Finite

/-! # A norm criterion for nondegenerate Lucas pairs -/

namespace MetaMathlibExt

/-- **Lucas nondegeneracy from unequal root norms.** Let $P,Q$ be integers with $Q \ne 0$.
If every pair of complex roots with sum $P$ and product $Q$ has unequal norms, then $(P,Q)$
is nondegenerate: the quotient of the roots cannot be a root of unity. -/
public theorem IsNondegenerateLucasPair.of_norm_ne {P Q : ℤ} (hQ : Q ≠ 0)
    (hne : ∀ α β : ℂ, α + β = (P : ℂ) → α * β = (Q : ℂ) → ‖α‖ ≠ ‖β‖) :
    IsNondegenerateLucasPair P Q := by
  refine ⟨hQ, fun α β hsum hprod hfin => hne α β hsum hprod ?_⟩
  have hβ : β ≠ 0 := by
    intro hz
    have hzero : (Q : ℂ) = 0 := by rw [← hprod, hz, mul_zero]
    exact hQ (Int.cast_eq_zero.mp hzero)
  have hnorm := hfin.norm_eq_one
  rw [norm_div] at hnorm
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp hnorm

end MetaMathlibExt
