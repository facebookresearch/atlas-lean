/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ProperIdealPrimeIndex

open PeriodPair

/-- The product `𝔭𝔟` has index `p` in `𝔟`. -/
example {𝒪 : Subring ℂ} {ω : ℂ} (hω : ω.im ≠ 0) (h𝒪 : (𝒪 : Set ℂ) = (ofTau ω hω).lattice)
    {P B : PeriodPair} (hP : P.IsProperIdeal 𝒪) (hPle : (P.lattice : Set ℂ) ⊆ 𝒪) {p : ℕ}
    (hp : p.Prime)
    (hPidx : P.lattice.toAddSubgroup.relIndex (ofTau ω hω).lattice.toAddSubgroup = p)
    (hB : B.IsProperIdeal 𝒪) :
    (P.lattice * B.lattice).toAddSubgroup.relIndex B.lattice.toAddSubgroup = p :=
  (lattice_mul_le_and_relIndex_eq_of_relIndex_eq_prime hω h𝒪 hP hPle hp hPidx hB).2
