/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Elliptic.ConjugateLattice

/-- Conjugating twice gives back the `j`-invariant. -/
example (L : PeriodPair) : L.conj.conj.jInvariant = L.jInvariant := by
  rw [PeriodPair.jInvariant_conj, PeriodPair.jInvariant_conj, Complex.conj_conj]
