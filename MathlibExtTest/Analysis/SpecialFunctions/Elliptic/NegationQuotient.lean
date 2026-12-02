/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.NegationQuotient

@[expose] public section

open OnePoint

namespace MathlibExtTest.NegationQuotient

/-! The quotient of a complex torus by `z ↦ -z` is homeomorphic to the Riemann sphere, through
`℘`; lattice points go to `∞`. -/

example (L : PeriodPair) : Nonempty (L.NegQuotient ≃ₜ OnePoint ℂ) :=
  ⟨L.negQuotientHomeomorph⟩

example (L : PeriodPair) :
    L.negQuotientHomeomorph (Quotient.mk _ (Submodule.Quotient.mk 0)) = ∞ := by
  rw [PeriodPair.negQuotientHomeomorph_mk, L.weierstrassPOnePoint_of_mem L.lattice.zero_mem]

example (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.negQuotientHomeomorph (Quotient.mk _ (Submodule.Quotient.mk z)) =
      (L.weierstrassP z : OnePoint ℂ) := by
  rw [PeriodPair.negQuotientHomeomorph_mk, L.weierstrassPOnePoint_of_notMem hz]

/-! The classes of `z` and `-z` coincide. -/

example (L : PeriodPair) (z : ℂ) :
    (Quotient.mk _ (Submodule.Quotient.mk z) : L.NegQuotient) =
      Quotient.mk _ (Submodule.Quotient.mk (-z)) :=
  Quotient.sound (Or.inr (Submodule.Quotient.mk_neg ..))

/-! The quotient is compact, as a quotient of the compact torus. -/

example (L : PeriodPair) : CompactSpace L.NegQuotient :=
  inferInstance

end MathlibExtTest.NegationQuotient
