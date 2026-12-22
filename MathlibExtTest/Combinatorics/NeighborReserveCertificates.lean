/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NeighborReserveCertificates
import Mathlib.Tactic

/-! # Robust representatives of neighborhood families

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan defines vertex expansion using neighborhood sizes. Erasure thresholds, weighted failure costs and Hall obstructions are proved here. -/

open MathlibExt.Combinatorics.NeighborReserveCertificates Finset
namespace NeighborReserveCertificatesTest
-- Two requests share three possible sites. Erasing any one leaves enough room for both;
-- erasing sites 0 and 1 at once prevents all injective assignments.
private def N (_ : Bool) : Finset (Fin 3) := univ
example : ∀ D : Finset (Fin 3), D.card ≤ 1 → Routes N D := by
  apply (reserve N 1).mpr; decide +kernel
example : ¬ Routes N {0,1} := by
  rintro ⟨f,inj,h⟩; have a := h true; have b := h false
  have e (i : Fin 3) : i ∈ N true \ {0,1} → i=2 := by revert i; decide +kernel
  exact (by decide : true ≠ false) (inj ((e _ a).trans (e _ b).symm))
end NeighborReserveCertificatesTest
