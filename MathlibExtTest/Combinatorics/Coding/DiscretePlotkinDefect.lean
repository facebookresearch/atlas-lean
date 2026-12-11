/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.DiscretePlotkinDefect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace DiscretePlotkinTest
open MathlibExt.Combinatorics.Coding.DiscretePlotkin Finset

-- The uncorrected bound allows M=3 binary words at length 4 and distance 3, exactly at equality.
-- The remainders of the four column sums exclude it: the strengthened right side is 32, not 36.
example : (2 : ℤ) * 3 * (3-1) * 3 = 4 * (2-1) * 3^2 ∧
    ¬∃ C : Finset (Fin 4 → Bool), C.card = 3 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
  refine ⟨by decide, ?_⟩
  rintro ⟨C,hC,hd⟩
  have h := (rounded C hd).1
  norm_num [hC] at h

-- A set of three length-three words really does attain rounded equality at distance two.
private def triple : Finset (Fin 3 → Bool) :=
  {![false,false,false], ![true,true,false], ![true,false,true]}
example : triple.card = 3 ∧ (∀ x ∈ triple, ∀ y ∈ triple, x ≠ y → hammingDist x y = 2) ∧
    (∀ j u, count triple j u = 1 ∨ count triple j u = 2) := by decide +kernel

-- Perfect column balance does not force equal pair distances: 00 and 11 differ twice.
example : let C := (univ : Finset (Fin 2 → Bool))
    (∀ j u, count C j u = 2) ∧ (∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = 2) := by decide +kernel
end DiscretePlotkinTest
