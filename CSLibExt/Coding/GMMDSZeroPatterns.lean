/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin

/-!
# Zero patterns of MDS generator matrices

Prescribed positions must vanish; no condition is imposed on the other entries.
See S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018, §1.
-/

@[expose] public section

namespace Cslib.CodingTheory.GMMDS

/-- For every nonempty choice of rows, its size plus the number of coordinates required
by all its rows to vanish is at most the dimension of the code. The row sets contain
required zeros, not the full zero sets of a realizing matrix. -/
def IsAdmissible {k n : ℕ} (Z : Fin k → Finset (Fin n)) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty →
    (Finset.univ.filter fun j ↦ ∀ i ∈ I, j ∈ Z i).card + I.card ≤ k

end Cslib.CodingTheory.GMMDS
