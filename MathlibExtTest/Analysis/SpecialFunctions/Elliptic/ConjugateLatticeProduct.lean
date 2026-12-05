/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Elliptic.ConjugateLatticeProduct

/-- Conjugation turns `j(𝔞𝔟)` into `j(𝔞̄𝔟̄)`. -/
example {A B L₁ L₂ : PeriodPair} (h₁ : L₁.lattice = A.lattice * B.lattice)
    (h₂ : L₂.lattice = A.conj.lattice * B.conj.lattice) :
    L₂.jInvariant = starRingEnd ℂ L₁.jInvariant :=
  (PeriodPair.conj_jInvariant_of_lattice_eq_mul h₁ h₂).symm
